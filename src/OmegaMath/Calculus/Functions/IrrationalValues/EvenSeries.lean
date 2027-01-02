/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.FiniteRatioDenominatorClear
public import OmegaMath.Calculus.Functions.IrrationalValues.ScaledError
public import OmegaMath.Data.FiniteRatio.Power

/-!
Omega original.

The partial sums of `Σ y ^ k / (2 k)!` at a nonzero rational `y` stay away from every rational
number `r`: the error `(2 m)! |r - Σ_{k ≤ m} y ^ k / (2 k)!|` exceeds every geometric sequence.
Since the error of the partial sums from the number itself is small on this scale, the number is not
`r`.
-/

noncomputable section

@[expose] public section

namespace Omega.LinearForms

open Omega.Polynomial (Expr prove proveOf proveOf₂ e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofInt ofNat natDiv)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioPolynomial (ratios ratiosLaws)
open JetSeq (factorial factorial_succ)

private def e8 : Expr := .var Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ
private def e9 : Expr := .var Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ
private def e10 : Expr := .var Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ

/-! ### Integers as ratios -/

private theorem ofInt_add (a b : Int) :
    Equivalent (ofInt (a.add b)) ((ofInt a).add (ofInt b)) :=
  prove intRing intRingLaws (.cons a (.cons b (.nil intRing))) ((e0.add e1).mul .one)
    (((e0.mul .one).add (e1.mul .one)).mul .one) rfl

private theorem ofInt_mul (a b : Int) :
    Equivalent (ofInt (a.mul b)) ((ofInt a).mul (ofInt b)) := equivalent_refl _

private theorem ofInt_pow (a : Int) (n : Nat) :
    Equivalent (ofInt (intRing.powNat a n)) (ratios.pow (ofInt a) n) :=
  Nat.rec (motive := fun n => Equivalent (ofInt (intRing.powNat a n)) (ratios.pow (ofInt a) n))
    (equivalent_refl one)
    (fun n ih => equivalent_trans (ofInt_mul a (intRing.powNat a n))
      (FiniteRatio.mul_congr (equivalent_refl _) ih)) n

private theorem abs_ofInt (a : Int) : Equivalent (ofInt a).abs (ofNat a.natAbs) :=
  have natural (n : Nat) : Equivalent (ofInt (Int.ofNat n)).abs (ofNat n) :=
    FiniteRatio.abs_of_nonneg (FiniteRatio.natDiv_nonneg n Nat.one)
  (Int.natAbs_eq a).elim
    (fun e => Eq.subst (motive := fun t : Int => Equivalent (ofInt t).abs (ofNat a.natAbs)) e.symm
      (natural a.natAbs))
    (fun e => Eq.subst (motive := fun t : Int => Equivalent (ofInt t).abs (ofNat a.natAbs)) e.symm
      (equivalent_trans (FiniteRatio.abs_neg (ofInt (Int.ofNat a.natAbs))) (natural a.natAbs)))

private theorem ofNat_lt {a b : Nat} (h : Nat.lt a b) : Lt (ofNat a) (ofNat b) :=
  (FiniteRatio.natDiv_lt_iff Nat.zero_lt_one Nat.zero_lt_one).mpr
    (Nat.mul_lt_mul_of_pos_right h Nat.zero_lt_one)

private theorem pow_mul (a b : FiniteRatio) (n : Nat) :
    Equivalent (ratios.pow (a.mul b) n) ((ratios.pow a n).mul (ratios.pow b n)) :=
  Nat.rec (motive := fun n =>
      Equivalent (ratios.pow (a.mul b) n) ((ratios.pow a n).mul (ratios.pow b n)))
    (equivalent_symm (rationalRingLaws.mul_one one))
    (fun n ih => equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _) ih)
      (FiniteRatio.mul_mul_mul_comm a b (ratios.pow a n) (ratios.pow b n))) n

/-! ### The partial sums -/

/-- The partial sum `Σ_{k ≤ m} y ^ k / (2 k)!`. -/
def evenSum (y : FiniteRatio) (m : Nat) : FiniteRatio :=
  Nat.rec (motive := fun _ => FiniteRatio) one
    (fun m t => t.add ((ratios.pow y m.succ).mul (natDiv Nat.one (evenFactorial m.succ)))) m

/-- Equal arguments give equal partial sums. -/
theorem evenSum_congr {y z : FiniteRatio} (h : Equivalent y z) (m : Nat) :
    Equivalent (evenSum y m) (evenSum z m) :=
  Nat.rec (motive := fun m => Equivalent (evenSum y m) (evenSum z m)) (equivalent_refl one)
    (fun m ih => FiniteRatio.add_congr ih
      (FiniteRatio.mul_congr (ratiosLaws.pow_congr h m.succ) (equivalent_refl _))) m

private theorem factorial_mul_inv (n : Nat) :
    Equivalent ((ofNat (factorial n)).mul (natDiv Nat.one (factorial n))) one :=
  have positive : Nat.lt Nat.zero (factorial n) := Nat.zero_lt_succ _
  equivalent_trans (FiniteRatio.natDiv_mul (factorial n) Nat.one Nat.zero_lt_one positive)
    ((FiniteRatio.natDiv_equivalent_iff (Arithmetic.mul_pos Nat.zero_lt_one positive)
      Nat.zero_lt_one).mpr (Nat.mul_comm ((factorial n).mul Nat.one) Nat.one |>.trans
        (congrArg Nat.one.mul ((Nat.mul_one _).trans (Nat.one_mul _).symm))))

/-- For `c = d y` and `p = q r` the scaled error is
`q d ^ m (2 m)! (r - Σ_{k ≤ m} y ^ k / (2 k)!)`. -/
theorem scaledError_eq {c d p q : Int} {y r : FiniteRatio}
    (hy : Equivalent ((ofInt d).mul y) (ofInt c)) (hr : Equivalent ((ofInt q).mul r) (ofInt p))
    (m : Nat) : Equivalent (ofInt (scaledError c d p q m))
      ((ofInt q).mul ((ratios.pow (ofInt d) m).mul
        ((ofNat (evenFactorial m)).mul (r.sub (evenSum y m))))) :=
  let Q := ofInt q
  let D := ofInt d
  Nat.rec (motive := fun m => Equivalent (ofInt (scaledError c d p q m))
      (Q.mul ((ratios.pow D m).mul ((ofNat (evenFactorial m)).mul (r.sub (evenSum y m))))))
    (equivalent_trans (ofInt_add p q.neg) (proveOf rationalRingLaws
      (.cons (ofInt p) (.cons Q (.cons r (.nil rationalRing)))) (e0.add e1.neg)
      (e1.mul (Expr.one.mul (Expr.one.mul (e2.add Expr.one.neg)))) (.neg .one) (e1.mul e2) e0 hr
        rfl))
    (fun m ih =>
      let E := ofNat (evenFactorial m)
      let E' := ofNat (evenFactorial m.succ)
      let W := ofNat (weight m)
      let t := natDiv Nat.one (evenFactorial m.succ)
      have powers : Equivalent (ofInt (intRing.powNat c m.succ))
          ((D.mul (ratios.pow D m)).mul (ratios.pow y m.succ)) :=
        equivalent_trans (ofInt_pow c m.succ) (equivalent_trans
          (ratiosLaws.pow_congr (equivalent_symm hy) m.succ) (pow_mul D y m.succ))
      have next : Equivalent E' (W.mul E) :=
        ratiosLaws.of_eq (congrArg ofNat (evenFactorial_succ m))
      have shape : Equivalent (ofInt (scaledError c d p q m.succ))
          (((W.mul D).mul (ofInt (scaledError c d p q m))).add
            ((ofInt (intRing.powNat c m.succ)).mul Q).neg) := ofInt_add _ _
      equivalent_trans shape (proveOf₄ rationalRingLaws
        (.cons W (.cons D (.cons Q (.cons (ratios.pow D m) (.cons E (.cons r
          (.cons (evenSum y m) (.cons (ofInt (intRing.powNat c m.succ))
          (.cons (ratios.pow y m.succ) (.cons E' (.cons t
          (.cons (ofInt (scaledError c d p q m)) (.nil rationalRing)))))))))))))
        (((e0.mul e1).mul (.var 11)).add
          (e7.mul e2).neg)
        (e2.mul ((e1.mul e3).mul (e9.mul (e5.add (e6.add (e8.mul e10)).neg))))
        (e0.mul e1) (.var 11)
        (e2.mul (e3.mul (e4.mul (e5.add e6.neg))))
        e2.neg e7 ((e1.mul e3).mul e8)
        ((e2.mul (e1.mul e3)).mul (e5.add e6.neg)).neg e9 (e0.mul e4)
        ((e2.mul (e1.mul e3)).mul e8) (e9.mul e10) .one ih powers next
        (factorial_mul_inv (m.succ.add m.succ)) rfl)) m

/-- For a nonzero rational `y`, a rational `r` and natural numbers `C` and `b` the inequality
`(2 m)! |r - Σ_{k ≤ m} y ^ k / (2 k)!| > C b ^ m` holds from some `m` on. -/
theorem eventually_lt_error {y : FiniteRatio} (hy : Not (Equivalent y zero)) (r : FiniteRatio)
    (C b : Nat) : Exists fun N : Nat => ∀ m, Nat.le N m → Lt (ofNat (C.mul (b.pow m)))
      ((ofNat (evenFactorial m)).mul (r.sub (evenSum y m)).abs) :=
  let c := y.num
  let d := IntRatio.denominator y.denPred
  let q := IntRatio.denominator r.denPred
  have hc : Not (Eq c Int.zero) := fun e => hy (FiniteRatio.equivalent_zero_iff_num_eq_zero.mpr e)
  have hd : Not (Eq d Int.zero) := FiniteRatioDenominatorClear.denominator_num_ne_zero y
  have hq : Not (Eq q Int.zero) := FiniteRatioDenominatorClear.denominator_num_ne_zero r
  (eventually_lt_natAbs_scaledError hc hd hq r.num (q.natAbs.mul C) (d.natAbs.mul b)).elim
    fun N hN => Exists.intro N (fun m l =>
      let F := (ofNat (evenFactorial m)).mul (r.sub (evenSum y m)).abs
      let u := ofNat (q.natAbs.mul (d.natAbs.pow m))
      have positive : Lt zero u := FiniteRatio.ofNat_pos (Arithmetic.mul_pos
        (Nat.pos_of_ne_zero (fun z => hq (Int.natAbs_eq_zero.mp z)))
        (Nat.pow_pos (Nat.pos_of_ne_zero (fun z => hd (Int.natAbs_eq_zero.mp z)))))
      have left : Equivalent (ofNat ((q.natAbs.mul C).mul ((d.natAbs.mul b).pow m)))
          (u.mul (ofNat (C.mul (b.pow m)))) :=
        ratiosLaws.of_eq (congrArg ofNat ((congrArg (q.natAbs.mul C).mul
          (Nat.mul_pow d.natAbs b m)).trans (Int.ofNat_inj.mp (prove intRing intRingLaws
            (.cons (Int.ofNat q.natAbs) (.cons (Int.ofNat C) (.cons (Int.ofNat (d.natAbs.pow m))
              (.cons (Int.ofNat (b.pow m)) (.nil intRing))))) ((e0.mul e1).mul (e2.mul e3))
            ((e0.mul e2).mul (e1.mul e3)) rfl))))
      have power : Equivalent (ratios.pow (ofInt d) m).abs (ofNat (d.natAbs.pow m)) :=
        equivalent_trans (FiniteRatio.abs_congr (equivalent_symm (ofInt_pow d m)))
          (equivalent_trans (abs_ofInt _) (ratiosLaws.of_eq (congrArg ofNat (natAbs_powNat d m))))
      have right : Equivalent (ofNat (scaledError c d r.num q m).natAbs) (u.mul F) :=
        equivalent_trans (equivalent_symm (abs_ofInt _))
          (equivalent_trans (FiniteRatio.abs_congr (scaledError_eq
            (FiniteRatioDenominatorClear.denominator_mul y)
            (FiniteRatioDenominatorClear.denominator_mul r) m))
            (equivalent_trans (FiniteRatio.abs_mul _ _) (equivalent_trans
              (FiniteRatio.mul_congr (abs_ofInt q) (equivalent_trans (FiniteRatio.abs_mul _ _)
                (FiniteRatio.mul_congr power (FiniteRatio.abs_mul_of_nonneg_left
                  (FiniteRatio.natDiv_nonneg (evenFactorial m) Nat.one) (r.sub (evenSum y m))))))
              (equivalent_symm (rationalRingLaws.mul_assoc (ofNat q.natAbs)
                (ofNat (d.natAbs.pow m)) F)))))
      have scaled := FiniteRatio.lt_congr left right (ofNat_lt (hN m l))
      FiniteRatio.lt_iff_not_le.mpr (fun h => FiniteRatio.lt_iff_not_le.mp scaled
        (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.le_of_lt positive) h)))

end Omega.LinearForms
