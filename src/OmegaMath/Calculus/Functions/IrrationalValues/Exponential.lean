/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RatioInterval.Inverse
public import OmegaMath.Arithmetic.RatioInterval.Range
public import OmegaMath.Calculus.Functions.Elementary.Reciprocal
public import OmegaMath.Calculus.Functions.Exponential.Properties
public import OmegaMath.Calculus.Functions.Exponential.Trigonometric
public import OmegaMath.Calculus.Functions.IrrationalValues.Irrational
public import OmegaMath.Calculus.Functions.IrrationalValues.PartialSums

/-!
Omega original.

At a rational number `x` the numbers `exp(x)`, `sin(x)` and `cos(x)` are irrational exactly when `x`
is not zero. Irrational means that for every rational number some computed interval misses it. The
cosine and `exp(x) + exp(-x)` are values of the series `Σ y ^ k / (2 k)!`. The exponential function
follows from its inverse `exp(-x)`, and the sine from `cos(2 x) = 1 - 2 sin(x) ^ 2`.
-/

noncomputable section

@[expose] public section

namespace Omega.PowerSeries

open Omega.Polynomial (Expr Variables prove proveOf proveOf₂ e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one natDiv ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered Overlap AvoidsZero point)
open RatioInterval.Sequence (Convergent Irrational const)
open JetSeq (factorial)
open LinearForms (evenSum eventually_lt_error)

variable {D E : RatioInterval} {x : FiniteRatio}

private theorem square_ne_zero (h : Not (Equivalent x zero)) :
    Not (Equivalent (x.mul x) zero) := FiniteRatio.mul_ne_zero h h

private theorem pow_even_nat (b N : Nat) : Eq (b.pow (N.add N)) ((b.mul b).pow N) :=
  (Nat.pow_add b N N).trans (Nat.mul_pow b b N).symm

/-! ### The cosine -/

private theorem irrational_cos (hx : Inside (point x) D) (h : Not (Equivalent x zero)) :
    Irrational ((cos D).value x) := fun r =>
  have hy : Not (Equivalent (x.mul x).neg zero) := fun e => square_ne_zero h
    (equivalent_trans (equivalent_symm (FiniteRatio.neg_neg _))
      (equivalent_trans (FiniteRatio.neg_congr e) FiniteRatio.neg_zero))
  (exists_error_le bounded_cosSigns hx).elim fun C hC => hC.elim fun b hb =>
    (eventually_lt_error hy r C (b.mul b)).elim fun N hN =>
      Exists.intro (N.add N) (fun o => FiniteRatio.lt_iff_not_le.mp (hN N (Nat.le_refl N))
        (Eq.subst (motive := fun t => Le ((ofNat (factorial (N.add N))).mul
            (r.sub (evenSum (x.mul x).neg N)).abs) (ofNat (C.mul t))) (pow_even_nat b N)
          (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (FiniteRatio.mul_congr
            (equivalent_refl _) (FiniteRatio.abs_congr (FiniteRatio.add_congr (equivalent_refl r)
              (FiniteRatio.neg_congr (equivalent_symm (partialSum_cos_even x N)))))))
            (hb (N.add N) r o))))

private theorem rational_of_value {F : Integral.StreamExtension D} (hx : Inside (point x) D)
    (h : Equivalent x zero) {c : FiniteRatio}
    (m : ∀ (_ : Inside (point zero) D) (n : Nat), Mem c (F.value zero n)) :
    Not (Irrational (F.value x)) := fun i =>
  have h0 : Inside (point zero) D := RatioInterval.inside_congr
    (RatioInterval.Sequence.point_congr h) (RatioInterval.same_refl D) hx
  i.not_overlap c (fun n => RatioInterval.overlap_congr (F.value_congr h0 (equivalent_symm h) n)
    (RatioInterval.same_refl _) (RatioInterval.overlap_of_mem (F.ordered_value h0 n)
      (RatioInterval.ordered_point c) (m h0 n) (RatioInterval.mem_point c)))

/-- At a rational number the cosine is irrational exactly when the number is not zero. -/
theorem cos_irrational_iff (hx : Inside (point x) D) :
    Iff (Irrational ((cos D).value x)) (Not (Equivalent x zero)) :=
  Iff.intro (fun i h => rational_of_value hx h (fun h0 => one_mem_cos_zero h0) i)
    (irrational_cos hx)

/-! ### The exponential function -/

private theorem le_double_abs (x : FiniteRatio) : Le x.abs ((one.add one).mul x).abs :=
  have two : Le zero (one.add one) := ratioOrderedLaws.add_nonneg FiniteRatio.zero_le_one
    FiniteRatio.zero_le_one
  FiniteRatio.le_trans (FiniteRatio.le_congr (rationalRingLaws.add_zero x.abs)
    (prove rationalRing rationalRingLaws (.cons x.abs (.nil rationalRing)) (e0.add e0)
      ((Expr.one.add .one).mul e0) rfl)
    (FiniteRatio.add_le_add (FiniteRatio.le_refl x.abs) (FiniteRatio.abs_nonneg x)))
    (FiniteRatio.ge_of_equivalent (FiniteRatio.abs_mul_of_nonneg_left two x))

/-- For a rational number `x` that is not zero, `exp(x) + exp(-x)` is irrational. -/
theorem exp_add_exp_neg_irrational (hx : Inside (point x) D) (hy : Inside (point x.neg) E)
    (h : Not (Equivalent x zero)) :
    Irrational (RatioInterval.Sequence.add ((exp D).value x) ((exp E).value x.neg)) := fun r =>
  let two := one.add one
  let y := x.mul x
  (exists_error_le bounded_ones hx).elim fun C hC => hC.elim fun b hb =>
  (exists_error_le bounded_ones hy).elim fun C' hC' => hC'.elim fun b' hb' =>
    let B := b.add b'
    (eventually_lt_error (square_ne_zero h) r.half (C.add C') (B.mul B)).elim fun N hN =>
      let n := N.add N
      let F := ofNat (factorial n)
      let P := partialSum (divided ones) n x
      let P' := partialSum (divided ones) n x.neg
      let T := evenSum y N
      Exists.intro n (fun o =>
        (RatioInterval.exists_add_of_overlap ((exp D).ordered_value hx n)
          ((exp E).ordered_value hy n) (RatioInterval.ordered_point r)
          (RatioInterval.overlap_symm o)).elim fun p hp => hp.elim fun q hq =>
          have sum : Equivalent (p.add q) r :=
            FiniteRatio.le_antisymm hq.right.right hq.right.left
          have distance : Equivalent (two.mul (r.half.sub T)) ((p.sub P).add (q.sub P')) :=
            proveOf₂ rationalRingLaws (.cons r.half (.cons T (.cons p (.cons P (.cons q (.cons P'
                (.nil rationalRing))))))) ((Expr.one.add .one).mul (e0.add e1.neg))
              ((e2.add e3.neg).add (e4.add e5.neg)) .one (e0.add e0) (e2.add e4)
              .one (e3.add e5) ((Expr.one.add .one).mul e1)
              (equivalent_trans (FiniteRatio.half_add_half r) (equivalent_symm sum))
              (partialSum_exp_even x N) rfl
          have positive : Le zero F := FiniteRatio.natDiv_nonneg (factorial n) Nat.one
          have bound : Le (F.mul (r.half.sub T).abs)
              ((ofNat (C.mul (b.pow n))).add (ofNat (C'.mul (b'.pow n)))) :=
            FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonneg_left positive
              (FiniteRatio.le_trans (le_double_abs (r.half.sub T))
                (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
                  (FiniteRatio.abs_congr distance)) (FiniteRatio.abs_add_le _ _))))
              (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
                (rationalRingLaws.mul_add F _ _)) (FiniteRatio.add_le_add
                  (hb n p hq.left.left) (hb' n q hq.left.right)))
          have natural : Nat.le ((C.mul (b.pow n)).add (C'.mul (b'.pow n)))
              ((C.add C').mul (B.pow n)) :=
            Nat.le_trans (Nat.add_le_add
              (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.le_add_right b b') n))
              (Nat.mul_le_mul_left C' (Nat.pow_le_pow_left (Nat.le_add_left b' b) n)))
              (Nat.le_of_eq (Nat.add_mul C C' (B.pow n)).symm)
          have total : Le ((ofNat (C.mul (b.pow n))).add (ofNat (C'.mul (b'.pow n))))
              (ofNat ((C.add C').mul ((B.mul B).pow N))) :=
            FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
              (FiniteRatio.natDiv_add _ _ Nat.zero_lt_one Nat.zero_lt_one))
              ((FiniteRatio.natDiv_le_iff Nat.zero_lt_one Nat.zero_lt_one).mpr
                (Nat.mul_le_mul_right Nat.one (Nat.le_trans (Nat.le_of_eq
                  (Eq.map₂ Nat.add (Nat.mul_one _) (Nat.mul_one _))) (Nat.le_trans natural
                    (Nat.le_of_eq (congrArg (C.add C').mul (pow_even_nat B N)))))))
          FiniteRatio.lt_iff_not_le.mp (hN N (Nat.le_refl N)) (FiniteRatio.le_trans bound total))

private theorem irrational_exp (hx : Inside (point x) D) (h : Not (Equivalent x zero)) :
    Irrational ((exp D).value x) :=
  let N := expLevel D x
  let δ := expFloor x
  let A : Nat → RatioInterval := fun k => (exp D).value x (k.add N)
  let E := around x.neg
  let K : RatioInterval := ⟨δ, ((exp D).value x N).upper⟩
  have hy : Inside (point x.neg) E := self_inside_around x.neg
  have pos := exp_pos hx
  have above (k : Nat) : Le δ (A k).lower := pos.right (k.add N) (Nat.le_add_left N k)
  have cA : Convergent A := ((exp D).convergent_value hx).sample
    (RatioInterval.Sequence.shift_monotone N) (fun k => Nat.le_add_right k N)
  have inK (k : Nat) : Inside (A k) K := And.intro (above k)
    ((exp D).nested_value hx N (k.add N) (Nat.le_add_left N k)).right
  have awayK : AvoidsZero K := Or.inl (And.intro pos.left
    (FiniteRatio.lt_of_lt_of_le pos.left (FiniteRatio.le_trans (pos.right N (Nat.le_refl N))
      ((exp D).ordered_value hx N))))
  have away (k : Nat) : AvoidsZero (A k) :=
    Integral.avoidsZero_of_inside_avoidsZero awayK (cA.ordered k) (inK k)
  have inverse {u : FiniteRatio} {k : Nat} (hu : Inside (point u) (A k)) :
      Inside (point u.inv) (A k).inv :=
    (RatioInterval.inside_inv_iff (I := point u) (Integral.avoidsZero_of_inside_avoidsZero (away k)
      (RatioInterval.ordered_point u) hu) (away k)).mpr hu
  let I := RatioInterval.Sequence.add ((exp D).value x) ((exp E).value x.neg)
  let B : Nat → RatioInterval :=
    (Integral.StreamExtension.reciprocal K awayK).along A
  have cB : Convergent B := (Integral.StreamExtension.reciprocal K awayK).convergent_along cA inK
  have meets : RatioInterval.Sequence.Overlap I (RatioInterval.Sequence.add A B) := fun k =>
    let n := k.add N
    have l : Nat.le k n := Nat.le_add_right k N
    have whole : Overlap ((exp E).value x.neg n) (A k).inv :=
      ((RatioInterval.mul_range _ _ one).mp
        (RatioInterval.overlap_symm (exp_mul_exp_neg hx hy n))).elim fun u hu =>
        hu.elim fun _ hv =>
          RatioInterval.overlap_of_mem ((exp E).ordered_value hy n)
            (RatioInterval.ordered_congr (RatioInterval.same_refl _) (cB.ordered k)) hv.right.left
            (RatioInterval.mem_congr (equivalent_symm (FiniteRatio.equivalent_inv_of_mul_eq_one
              (equivalent_symm hv.right.right))) (RatioInterval.mem_of_inside
                (RatioInterval.ordered_point u.inv) (inverse
                  ((RatioInterval.mem_iff_of_ordered (cA.ordered k)).mp hv.left))
                (RatioInterval.mem_point u.inv)))
    RatioInterval.overlap_add
      (RatioInterval.overlap_of_inside (cA.ordered k) ((exp D).nested_value hx k n l)
        (RatioInterval.inside_refl _))
      (RatioInterval.Sequence.overlap_mono (J := (A k).inv) whole ((exp E).nested_value hy k n l)
        (RatioInterval.inside_refl _))
  have J : Irrational (RatioInterval.Sequence.add A B) :=
    (exp_add_exp_neg_irrational hx hy h).of_overlap
      (((exp D).convergent_value hx).add ((exp E).convergent_value hy)).nested (cA.add cB) meets
  have shifted : Irrational A := J.of_image (fun r => r.add r.inv) (fun r n o =>
    RatioInterval.overlap_add (I := A n) (I' := point r) (J := B n) (J' := point r.inv) o
      (inverse o))
  fun r => (shifted r).elim (fun k hk => Exists.intro (k.add N) hk)

/-- At a rational number the exponential function is irrational exactly when the number is not
zero. -/
theorem exp_irrational_iff (hx : Inside (point x) D) :
    Iff (Irrational ((exp D).value x)) (Not (Equivalent x zero)) :=
  Iff.intro (fun i h => rational_of_value hx h (fun h0 => one_mem_exp_zero h0) i)
    (irrational_exp hx)

/-! ### The sine -/

private theorem irrational_sin (hx : Inside (point x) D) (h : Not (Equivalent x zero)) :
    Irrational ((sin D).value x) :=
  let E := around (x.add x)
  let s := (sin D).value x
  let c := (cos D).value x
  let S := RatioInterval.Sequence.mul s s
  let C := RatioInterval.Sequence.mul c c
  let J := RatioInterval.Sequence.add (const one)
    (RatioInterval.Sequence.neg (RatioInterval.Sequence.add S S))
  have double : Not (Equivalent (x.add x) zero) := fun e => h
    (FiniteRatio.le_antisymm
      ((FiniteRatio.le_total x zero).elim (fun l => l) (fun l => FiniteRatio.le_trans
        (FiniteRatio.le_congr (rationalRingLaws.add_zero x) (equivalent_refl _)
          (FiniteRatio.add_le_add_left l x)) (FiniteRatio.le_of_equivalent e)))
      ((FiniteRatio.le_total zero x).elim (fun l => l) (fun l => FiniteRatio.le_trans
        (FiniteRatio.ge_of_equivalent e) (FiniteRatio.le_congr (equivalent_refl _)
          (rationalRingLaws.add_zero x) (FiniteRatio.add_le_add_left l x)))))
  have h2 : Inside (point (x.add x)) E := self_inside_around (x.add x)
  have cs : Convergent s := (sin D).convergent_value hx
  have cc : Convergent c := (cos D).convergent_value hx
  have cS : Convergent S := cs.mul cs
  have cC : Convergent C := cc.mul cc
  have cJ : Convergent J := (RatioInterval.Sequence.convergent_const one).add (cS.add cS).neg
  have circle : RatioInterval.Sequence.Overlap
      (RatioInterval.Sequence.add C (RatioInterval.Sequence.neg S)) J := fun n =>
    (RatioInterval.exists_add_of_overlap (cC.ordered n) (cS.ordered n)
      (RatioInterval.ordered_point one) (cos_mul_self_add_sin_mul_self hx hx n)).elim fun u hu =>
        hu.elim fun v hv =>
          have sum : Equivalent (u.add v) one :=
            FiniteRatio.le_antisymm hv.right.right hv.right.left
          have hu' := RatioInterval.mem_of_inside (RatioInterval.ordered_point u) hv.left.left
            (RatioInterval.mem_point u)
          have hv' := RatioInterval.mem_of_inside (RatioInterval.ordered_point v) hv.left.right
            (RatioInterval.mem_point v)
          RatioInterval.overlap_of_mem ((cC.add cS.neg).ordered n) (cJ.ordered n)
            (RatioInterval.mem_add_of_ordered (cC.ordered n) (cS.neg.ordered n) hu'
              (RatioInterval.mem_neg_iff.mpr hv'))
            (RatioInterval.mem_congr (x := one.add (v.add v).neg)
              (proveOf rationalRingLaws (.cons u (.cons v (.nil rationalRing)))
                (Expr.one.add (e1.add e1).neg) (e0.add e1.neg) (.neg .one) (e0.add e1) .one sum rfl)
              (RatioInterval.mem_add_of_ordered (RatioInterval.ordered_point one)
                ((cS.add cS).neg.ordered n) (RatioInterval.mem_point one)
                (RatioInterval.mem_neg_iff.mpr (RatioInterval.mem_add_of_ordered (cS.ordered n)
                  (cS.ordered n) hv' hv'))))
  have nI := ((cos E).convergent_value h2).nested
  have J' : Irrational J := (irrational_cos h2 double).of_overlap nI cJ
    (RatioInterval.Sequence.overlap_trans_of_convergent nI (convergent_cos_formula hx hx)
      cJ.nested (cos_add hx hx h2) circle)
  J'.of_image (fun r => one.add ((r.mul r).add (r.mul r)).neg) (fun r n o =>
    have square : Overlap (S n) (point (r.mul r)) :=
      RatioInterval.overlap_of_mem (cS.ordered n) (RatioInterval.ordered_point _)
        (RatioInterval.mem_mul ((RatioInterval.mem_iff_of_ordered (cs.ordered n)).mpr o)
          ((RatioInterval.mem_iff_of_ordered (cs.ordered n)).mpr o))
        (RatioInterval.mem_point _)
    RatioInterval.overlap_add (I := point one) (I' := point one) (J := ((S n).add (S n)).neg)
      (J' := (point ((r.mul r).add (r.mul r))).neg)
      ((RatioInterval.overlap_self_iff _).mpr (RatioInterval.ordered_point one))
      (RatioInterval.overlap_neg_iff.mpr (RatioInterval.overlap_add square square)))

/-- At a rational number the sine is irrational exactly when the number is not zero. -/
theorem sin_irrational_iff (hx : Inside (point x) D) :
    Iff (Irrational ((sin D).value x)) (Not (Equivalent x zero)) :=
  Iff.intro (fun i h => rational_of_value hx h (fun h0 => zero_mem_sin_zero h0) i)
    (irrational_sin hx)

end Omega.PowerSeries
