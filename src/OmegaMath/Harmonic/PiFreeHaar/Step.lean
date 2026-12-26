/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
import OmegaInit.Data.Nat.Lemmas
import OmegaMath.Algebra.QuadraticExt.Polynomial
import OmegaMath.Data.IntRatio.CommonDenominator
public import OmegaMath.Harmonic.PiFreeHaar.Moments

/-!
Omega original.

The step law of the even-coordinate moments of the unit three-sphere in each of the four
directions, the sum of the four neighbouring moments, and the fact that the step law together with
the value one at the origin determines every moment.
-/

noncomputable section

@[expose] public section

namespace Omega.Harmonic.PiFreeHaar

open Numerals
open IntRatio (Equivalent value equivalent_of_eq)
open Polynomial (Variables Expr e0 e1 e2 e3 e4 e5 e6 e7)

private theorem mul_ne_zero {a b : Nat} (ha : Not (Eq a Nat.zero)) (hb : Not (Eq b Nat.zero)) :
    Not (Eq (a.mul b) Nat.zero) := fun h => (Nat.mul_eq_zero.mp h).elim ha hb

/-- A factorial is not zero. -/
theorem fact_ne_zero (n : Nat) : Not (Eq (fact n) Nat.zero) :=
  Nat.rec (motive := fun n => Not (Eq (fact n) Nat.zero)) (Nat.succ_ne_zero Nat.zero)
    (fun k ih => mul_ne_zero ih (Nat.succ_ne_zero k)) n

/-- A power of four is not zero. -/
theorem pow4_ne_zero (n : Nat) : Not (Eq (pow4 n) Nat.zero) :=
  Nat.rec (motive := fun n => Not (Eq (pow4 n) Nat.zero)) (Nat.succ_ne_zero Nat.zero)
    (fun _ ih => mul_ne_zero ih (Nat.succ_ne_zero three)) n

/-- The numerator of the moment as a product of factorials. -/
def haarNumerator (a b c d : Nat) : Nat :=
  product4 (fact (two.mul a)) (fact (two.mul b)) (fact (two.mul c)) (fact (two.mul d))

/-- The denominator of the moment as a product of factorials and a power of four. -/
def haarDenominator (a b c d : Nat) : Nat :=
  (pow4 (sum4 a b c d)).mul
    ((fact (sum4 a b c d).succ).mul (product4 (fact a) (fact b) (fact c) (fact d)))

/-- The denominator of a moment is not zero. -/
theorem haarDenominator_ne_zero (a b c d : Nat) : Not (Eq (haarDenominator a b c d) Nat.zero) :=
  mul_ne_zero (pow4_ne_zero _) (mul_ne_zero (fact_ne_zero _) (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (fact_ne_zero a) (fact_ne_zero b)) (fact_ne_zero c)) (fact_ne_zero d)))

/-- Every moment with even exponents is positive, so quotients of moments are defined. -/
theorem haarMonomial_pos (a b c d : Nat) :
    IntRatio.Lt (IntRatio.ofInt Int.zero) (haarMonomial a b c d) :=
  IntRatio.value_pos (mul_ne_zero (mul_ne_zero (mul_ne_zero (fact_ne_zero _) (fact_ne_zero _))
    (fact_ne_zero _)) (fact_ne_zero _)) (haarDenominator_ne_zero a b c d)

/-- The ratio `(2a + 1) / (2 (m + 2))` between neighbouring moments of half degree `m` and
`m + 1`, where `a` is the exponent that grows. -/
def haarStep (a m : Nat) : IntRatio :=
  value (Int.ofNat (two.mul a).succ) (two.mul m.succ.succ)

private theorem product4_scale (k a b c d : Nat) :
    Eq (product4 (a.mul k) b c d) ((product4 a b c d).mul k) :=
  (congrArg (fun n : Nat => (n.mul c).mul d) (Nat.mul_right_comm a k b)).trans
    ((congrArg (fun n : Nat => n.mul d) (Nat.mul_right_comm (a.mul b) k c)).trans
      (Nat.mul_right_comm ((a.mul b).mul c) k d))

private theorem sum4_succ (a b c d : Nat) : Eq (sum4 a.succ b c d) (sum4 a b c d).succ :=
  (congrArg (fun n : Nat => (n.add c).add d) (Nat.succ_add a b)).trans
    ((congrArg (fun n : Nat => n.add d) (Nat.succ_add (a.add b) c)).trans
      (Nat.succ_add ((a.add b).add c) d))

private theorem double_succ (a : Nat) : Eq (two.mul a.succ) (two.mul a).succ.succ :=
  (Nat.mul_succ two a).trans
    ((Nat.add_succ (two.mul a) Nat.one).trans (congrArg Nat.succ (Nat.add_one (two.mul a))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul in
private theorem four_eq : Eq four (two.mul two) := rfl

/-- The moment law in the first direction: with `m = a + b + c + d`,
`H(a + 1, b, c, d) = H(a, b, c, d) (2a + 1) / (2 (m + 2))`. -/
theorem haarMonomial_succ_first (a b c d : Nat) :
    Equivalent (haarMonomial a.succ b c d)
      ((haarMonomial a b c d).mul (haarStep a (sum4 a b c d))) :=
  let m := sum4 a b c d
  let n := haarNumerator a b c d
  let odd := (two.mul a).succ
  let grow := two.mul a.succ
  let q := product4 (fact a) (fact b) (fact c) (fact d)
  let s := fact m.succ
  let p := pow4 m
  let far := two.mul m.succ.succ
  have factorial : Eq (fact grow) (((fact (two.mul a)).mul odd).mul grow) :=
    (congrArg fact (double_succ a)).trans
      (congrArg (Nat.mul ((fact (two.mul a)).mul odd)) (double_succ a).symm)
  have top : Eq (haarNumerator a.succ b c d) ((n.mul odd).mul grow) :=
    (congrArg (fun k => product4 k (fact (two.mul b)) (fact (two.mul c)) (fact (two.mul d)))
      factorial).trans
      ((product4_scale grow _ _ _ _).trans
        (congrArg (fun k : Nat => k.mul grow) (product4_scale odd _ _ _ _)))
  have bottom : Eq (haarDenominator a.succ b c d)
      ((p.mul (two.mul two)).mul ((s.mul m.succ.succ).mul (q.mul a.succ))) :=
    (Eq.map₂ (fun j k => (pow4 j).mul ((fact j.succ).mul k)) (sum4_succ a b c d)
      (product4_scale a.succ (fact a) (fact b) (fact c) (fact d))).trans
      (congrArg (fun k : Nat => (p.mul k).mul ((s.mul m.succ.succ).mul (q.mul a.succ))) four_eq)
  let vars := Variables.cons (Int.ofNat n) (Variables.cons (Int.ofNat odd)
    (Variables.cons (Int.ofNat two) (Variables.cons (Int.ofNat a.succ)
      (Variables.cons (Int.ofNat p) (Variables.cons (Int.ofNat s)
        (Variables.cons (Int.ofNat q) (Variables.cons (Int.ofNat m.succ.succ)
          (Variables.nil intRing))))))))
  have cross : Eq ((Int.ofNat (haarNumerator a.succ b c d)).mul
        (Int.ofNat ((haarDenominator a b c d).mul far)))
      (((Int.ofNat n).mul (Int.ofNat odd)).mul (Int.ofNat (haarDenominator a.succ b c d))) :=
    (congrArg (fun k : Nat => (Int.ofNat k).mul (Int.ofNat ((haarDenominator a b c d).mul far)))
      top).trans
      ((Polynomial.prove intRing intRingLaws vars
          (((e0.mul e1).mul (e2.mul e3)).mul ((e4.mul (e5.mul e6)).mul (e2.mul e7)))
          ((e0.mul e1).mul ((e4.mul (e2.mul e2)).mul ((e5.mul e7).mul (e6.mul e3)))) rfl).trans
        (congrArg (fun k : Nat => ((Int.ofNat n).mul (Int.ofNat odd)).mul (Int.ofNat k))
          bottom.symm))
  have product : Eq ((haarMonomial a b c d).mul (haarStep a m))
      (value ((Int.ofNat n).mul (Int.ofNat odd)) ((haarDenominator a b c d).mul far)) :=
    IntRatio.value_mul (Int.ofNat n) (Int.ofNat odd) (haarDenominator a b c d) far
  Eq.subst (motive := fun r => Equivalent (haarMonomial a.succ b c d) r) product.symm
    ((IntRatio.value_cross_iff _ _ _ _ (haarDenominator_ne_zero a.succ b c d)
      (mul_ne_zero (haarDenominator_ne_zero a b c d)
        (mul_ne_zero (Nat.succ_ne_zero Nat.one) (Nat.succ_ne_zero m.succ)))).mpr cross)

private theorem step_transport {x y u v : IntRatio} {k m n : Nat} (hx : Eq x u)
    (hy : Eq y v) (hm : Eq m n) (h : Equivalent u (v.mul (haarStep k m))) :
    Equivalent x (y.mul (haarStep k n)) :=
  (equivalent_of_eq hx).trans (h.trans
    (equivalent_of_eq (Eq.map₂ (fun z j => z.mul (haarStep k j)) hy.symm hm)))

/-- The moment law in the second direction. -/
theorem haarMonomial_succ_second (a b c d : Nat) :
    Equivalent (haarMonomial a b.succ c d)
      ((haarMonomial a b c d).mul (haarStep b (sum4 a b c d))) :=
  step_transport (haarMonomial_swap01 a b.succ c d) (haarMonomial_swap01 a b c d)
    (congrArg (fun n : Nat => (n.add c).add d) (Nat.add_comm b a))
    (haarMonomial_succ_first b a c d)

/-- The moment law in the third direction. -/
theorem haarMonomial_succ_third (a b c d : Nat) :
    Equivalent (haarMonomial a b c.succ d)
      ((haarMonomial a b c d).mul (haarStep c (sum4 a b c d))) :=
  step_transport (haarMonomial_swap12 a b c.succ d) (haarMonomial_swap12 a b c d)
    (congrArg (fun n : Nat => n.add d) (Nat.add_right_comm a c b))
    (haarMonomial_succ_second a c b d)

/-- The moment law in the fourth direction. -/
theorem haarMonomial_succ_fourth (a b c d : Nat) :
    Equivalent (haarMonomial a b c d.succ)
      ((haarMonomial a b c d).mul (haarStep d (sum4 a b c d))) :=
  step_transport (haarMonomial_swap23 a b c d.succ) (haarMonomial_swap23 a b c d)
    (Nat.add_right_comm (a.add b) d c) (haarMonomial_succ_third a b d c)

/-- The moment of the constant one is one. -/
theorem haarMonomial_zero :
    Equivalent (haarMonomial Nat.zero Nat.zero Nat.zero Nat.zero) (IntRatio.ofInt Int.one) :=
  haarKappaMoment_0

private theorem odd_cast (a : Nat) :
    Eq (Int.ofNat (two.mul a).succ) (((Int.ofNat two).mul (Int.ofNat a)).add Int.one) :=
  congrArg Int.ofNat (Nat.add_one (two.mul a)).symm

private theorem shift_cast (m : Nat) :
    Eq (Int.ofNat m.succ.succ) ((Int.ofNat m).add (Int.one.add Int.one)) :=
  congrArg Int.ofNat ((congrArg Nat.succ (Nat.add_one m).symm).trans
    (Nat.add_succ m Nat.one).symm)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul in
private theorem two_cast : Eq (Int.ofNat two) (Int.one.add Int.one) := rfl

/-- The four step ratios out of one exponent tuple add up to one. -/
theorem haarStep_sum (a b c d : Nat) :
    let m := sum4 a b c d
    Equivalent ((((haarStep a m).add (haarStep b m)).add (haarStep c m)).add (haarStep d m))
      (IntRatio.ofInt Int.one) :=
  let m := sum4 a b c d
  let e := two.mul m.succ.succ
  let o (k : Nat) := Int.ofNat (two.mul k).succ
  have he : Not (Eq e Nat.zero) :=
    mul_ne_zero (Nat.succ_ne_zero Nat.one) (Nat.succ_ne_zero m.succ)
  have collect := (IntRatio.add_congr_left ((IntRatio.add_congr_left
      (IntRatio.value_add_same (o a) (o b) e) (haarStep c m)).trans
        (IntRatio.value_add_same ((o a).add (o b)) (o c) e)) (haarStep d m)).trans
    (IntRatio.value_add_same (((o a).add (o b)).add (o c)) (o d) e)
  let t (k : Nat) := ((Int.one.add Int.one).mul (Int.ofNat k)).add Int.one
  have cast (k : Nat) : Eq (o k) (t k) :=
    (odd_cast k).trans (congrArg (fun z : Int => (z.mul (Int.ofNat k)).add Int.one) two_cast)
  let vars := Variables.cons (Int.ofNat a) (Variables.cons (Int.ofNat b)
    (Variables.cons (Int.ofNat c) (Variables.cons (Int.ofNat d) (Variables.nil intRing))))
  let w := Expr.one.add .one
  let s (x : Expr) := (w.mul x).add .one
  have total : Eq ((((o a).add (o b)).add (o c)).add (o d)) (Int.ofNat e) :=
    (Eq.map₂ Int.add (Eq.map₂ Int.add (Eq.map₂ Int.add (cast a) (cast b)) (cast c)) (cast d)).trans
      ((Polynomial.prove intRing intRingLaws vars
          ((((s e0).add (s e1)).add (s e2)).add (s e3))
          (w.mul ((((e0.add e1).add e2).add e3).add w)) rfl).trans
        (Eq.map₂ Int.mul two_cast (shift_cast m)).symm)
  collect.trans ((equivalent_of_eq (congrArg (fun k => value k e) total)).trans
    (IntRatio.value_self e he))

/-- The moments of the four neighbours in the next degree add up to the moment itself:
`H(a+1,b,c,d) + H(a,b+1,c,d) + H(a,b,c+1,d) + H(a,b,c,d+1) = H(a,b,c,d)`. -/
theorem haarMonomial_direction_sum (a b c d : Nat) :
    Equivalent ((((haarMonomial a.succ b c d).add (haarMonomial a b.succ c d)).add
        (haarMonomial a b c.succ d)).add (haarMonomial a b c d.succ))
      (haarMonomial a b c d) :=
  let h := haarMonomial a b c d
  let r (k : Nat) := haarStep k (sum4 a b c d)
  have steps := IntRatio.add_congr (IntRatio.add_congr (IntRatio.add_congr
    (haarMonomial_succ_first a b c d) (haarMonomial_succ_second a b c d))
    (haarMonomial_succ_third a b c d)) (haarMonomial_succ_fourth a b c d)
  have factor : Equivalent ((((h.mul (r a)).add (h.mul (r b))).add (h.mul (r c))).add
      (h.mul (r d))) (h.mul ((((r a).add (r b)).add (r c)).add (r d))) :=
    (IntRatio.add_congr_left ((IntRatio.add_congr_left (IntRatio.mul_add h (r a) (r b)).symm
      (h.mul (r c))).trans (IntRatio.mul_add h ((r a).add (r b)) (r c)).symm)
        (h.mul (r d))).trans
      (IntRatio.mul_add h (((r a).add (r b)).add (r c)) (r d)).symm
  steps.trans (factor.trans ((IntRatio.mul_congr (IntRatio.equivalent_refl h)
    (haarStep_sum a b c d)).trans (IntRatio.mul_one h)))

/-- A family of rational values that is one at the origin and obeys the step law in each of the
four directions is the family of moments. -/
theorem haarMonomial_unique (K : Nat → Nat → Nat → Nat → IntRatio)
    (origin : Equivalent (K Nat.zero Nat.zero Nat.zero Nat.zero) (IntRatio.ofInt Int.one))
    (first : ∀ a b c d, Equivalent (K a.succ b c d) ((K a b c d).mul (haarStep a (sum4 a b c d))))
    (second : ∀ a b c d, Equivalent (K a b.succ c d) ((K a b c d).mul (haarStep b (sum4 a b c d))))
    (third : ∀ a b c d, Equivalent (K a b c.succ d) ((K a b c d).mul (haarStep c (sum4 a b c d))))
    (fourth : ∀ a b c d, Equivalent (K a b c d.succ) ((K a b c d).mul (haarStep d (sum4 a b c d))))
    (a b c d : Nat) : Equivalent (K a b c d) (haarMonomial a b c d) :=
  let grow {x y u v r : IntRatio} (h : Equivalent x (u.mul r)) (g : Equivalent y (v.mul r))
      (ih : Equivalent u v) : Equivalent x y :=
    h.trans ((IntRatio.mul_congr_left ih r).trans g.symm)
  let z := Nat.zero
  have axis : Equivalent (K a z z z) (haarMonomial a z z z) :=
    Nat.rec (motive := fun a => Equivalent (K a z z z) (haarMonomial a z z z))
      (origin.trans haarMonomial_zero.symm)
      (fun k ih => grow (first k z z z) (haarMonomial_succ_first k z z z) ih) a
  have plane : Equivalent (K a b z z) (haarMonomial a b z z) :=
    Nat.rec (motive := fun b => Equivalent (K a b z z) (haarMonomial a b z z)) axis
      (fun k ih => grow (second a k z z) (haarMonomial_succ_second a k z z) ih) b
  have space : Equivalent (K a b c z) (haarMonomial a b c z) :=
    Nat.rec (motive := fun c => Equivalent (K a b c z) (haarMonomial a b c z)) plane
      (fun k ih => grow (third a b k z) (haarMonomial_succ_third a b k z) ih) c
  Nat.rec (motive := fun d => Equivalent (K a b c d) (haarMonomial a b c d)) space
    (fun k ih => grow (fourth a b c k) (haarMonomial_succ_fourth a b c k) ih) d

end Omega.Harmonic.PiFreeHaar
