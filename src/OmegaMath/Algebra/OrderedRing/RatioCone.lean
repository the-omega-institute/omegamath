/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

import all OmegaInit.Prelude
public import OmegaMath.Algebra.OrderedRing.Basic
public import OmegaMath.Algebra.RatioFeatureKernel

/-!
Omega original.

Every linearly ordered commutative ring that receives the ratios by a unital ring map is a ring
as in `RatioCone`: the map preserves nonnegativity by itself. Positive semidefinite rational
kernels therefore have nonnegative quadratic forms in every such ring.
-/

noncomputable section

@[expose] public section

namespace Omega.OrderedRingOps

variable {A : Type} {relation : A → A → Prop} {o : OrderedRingOps A relation}

/-- A map from the ratios to a linearly ordered commutative ring that respects equality of values,
sums, products and one respects nonnegativity, so it gives a ring as in `RatioCone`. -/
theorem Laws.ratioCone (law : o.Laws) {cast : FiniteRatio → A}
    (congr : ∀ {x y : FiniteRatio}, x.Equivalent y → o.ring.eqv (cast x) (cast y))
    (add : ∀ x y : FiniteRatio, o.ring.eqv (cast (x.add y)) (o.ring.add (cast x) (cast y)))
    (mul : ∀ x y : FiniteRatio, o.ring.eqv (cast (x.mul y)) (o.ring.mul (cast x) (cast y)))
    (one : o.ring.eqv (cast FiniteRatio.one) o.ring.one) :
    RatioCone o.ring (o.le o.ring.zero) cast :=
  let R := law.ring
  let Q := rationalRingLaws
  let whole (n : Nat) : FiniteRatio := ⟨Int.ofNat n, 0⟩
  have zero : o.ring.eqv (cast FiniteRatio.zero) o.ring.zero :=
    R.add_left_cancel (R.trans (R.symm (add FiniteRatio.zero FiniteRatio.zero))
      (R.trans (congr (Q.add_zero FiniteRatio.zero)) (R.symm (R.add_zero _))))
  have step : ∀ n : Nat, (whole n.succ).Equivalent ((whole n).add FiniteRatio.one) := fun n =>
    congrArg (fun k => Int.mul k Int.one)
      (congrArg (fun k => Int.add k Int.one) (Int.mul_one (Int.ofNat n))).symm
  have grow : ∀ n : Nat, o.ring.eqv (cast (whole n.succ))
      (o.ring.add (cast (whole n)) o.ring.one) := fun n =>
    R.trans (congr (step n)) (R.trans (add (whole n) FiniteRatio.one)
      (R.add_congr (R.refl _) one))
  have nonneg : ∀ n, o.le o.ring.zero (cast (whole n)) :=
    Nat.rec (motive := fun n => o.le o.ring.zero (cast (whole n)))
      (law.le_of_eqv (R.symm zero))
      (fun n ih => law.le_congr (R.refl _) (R.symm (grow n)) (law.add_nonneg ih law.zero_le_one))
  have pos : ∀ n : Nat, o.lt o.ring.zero (cast (whole n.succ)) := fun n =>
    law.lt_congr (R.refl _) (R.symm (grow n)) (law.lt_of_lt_of_le law.zero_lt_one
      (law.le_congr (R.zero_add o.ring.one) (R.refl _)
        (law.add_le_add (nonneg n) (law.le_refl o.ring.one))))
  { laws := R
    nonneg_congr := fun h => law.le_congr (R.refl _) h
    nonneg_add := law.add_nonneg
    nonneg_mul := law.mul_nonneg
    nonneg_square := law.square_nonneg
    cast_congr := congr
    cast_add := add
    cast_mul := mul
    cast_nonneg := fun {x} h =>
      (Int.NonNeg.rec (motive := fun z _ => Exists (fun n : Nat => Eq z (Int.ofNat n)))
        (fun n => Exists.intro n rfl) (FiniteRatio.zero_le_iff_num_nonneg.mp h)).elim (fun n e =>
        have clear : ((whole x.denPred.succ).mul x).Equivalent (whole n) :=
          let D := IntRatio.denominator x.denPred
          have wide : Eq (IntRatio.denominator (IntRatio.mulDenPred 0 x.denPred)) D :=
            (IntRatio.denominator_mul 0 x.denPred).trans (Int.one_mul D)
          (Int.mul_one (D.mul x.num)).trans ((Int.mul_comm D x.num).trans
            ((congrArg (fun k => Int.mul k D) e).trans
              (congrArg (Int.mul (Int.ofNat n)) wide.symm)))
        law.nonneg_of_mul_nonneg (pos x.denPred) (law.le_congr (R.refl _)
          (R.trans (congr (FiniteRatio.equivalent_symm clear)) (mul _ x)) (nonneg n))) }

/-- A positive semidefinite rational kernel has nonnegative quadratic forms in every linearly
ordered commutative ring that receives the ratios by a unital ring map. The ring has its elements
in `Type`. -/
theorem Laws.quadraticForm_nonneg (law : o.Laws) {cast : FiniteRatio → A}
    (congr : ∀ {x y : FiniteRatio}, x.Equivalent y → o.ring.eqv (cast x) (cast y))
    (add : ∀ x y : FiniteRatio, o.ring.eqv (cast (x.add y)) (o.ring.add (cast x) (cast y)))
    (mul : ∀ x y : FiniteRatio, o.ring.eqv (cast (x.mul y)) (o.ring.mul (cast x) (cast y)))
    (one : o.ring.eqv (cast FiniteRatio.one) o.ring.one) {X : Type} {K : X → X → FiniteRatio}
    (semidefinite : PositiveSemidefinite K) (n : Nat) (x : Nat → X) (w : Nat → A) :
    o.le o.ring.zero (quadraticForm o.ring (fun i j => cast (K (x i) (x j))) w n) :=
  semidefinite o.ring (o.le o.ring.zero) cast (law.ratioCone congr add mul one) n x w

end Omega.OrderedRingOps
