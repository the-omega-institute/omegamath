/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.DFiniteJet.Coefficients
public import OmegaMath.Calculus.Functions.Derivative

/-!
Omega original.

The series with coefficients `s k / k!`, where `|s k| ≤ 1`. For every natural number `b > 0` they
have a computable tail bound on `[-b, b]`. With `c = 2 b` the bound of order `n` is
`c ^ (c - n) / n!`, where the exponent is zero from `n = c` on, and `b ^ n` times this bound is at
most `c ^ c / 2 ^ n`.
-/

noncomputable section

@[expose] public section

namespace Omega.PowerSeries

open Omega.Polynomial (Variables prove e0)
open FiniteRatio (Le Equivalent zero one natDiv dyadic)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Overlap magnitude)
open RatioPolynomial (ratios ratiosLaws)
open JetSeq (factorial factorial_succ)

/-! ### Two inequalities for natural numbers -/

/-- `c c ^ (c - (n + 1)) ≤ c ^ (c - n) (n + 1)` with truncated differences. -/
theorem mul_pow_sub_le (c n : Nat) :
    Nat.le (c.mul (c.pow (c.sub n.succ))) ((c.pow (c.sub n)).mul n.succ) :=
  (Nat.lt_or_ge n c).elim
    (fun l =>
      have e : Eq (c.sub n) (c.sub n.succ).succ :=
        (Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt l)).symm
      Eq.subst (motive := fun k => Nat.le (c.mul (c.pow (c.sub n.succ))) ((c.pow k).mul n.succ))
        e.symm (Eq.subst (motive := fun t => Nat.le t
            (((c.pow (c.sub n.succ)).mul c).mul n.succ))
          (Nat.mul_comm (c.pow (c.sub n.succ)) c)
          (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ n))))
    (fun l =>
      have e : Eq (c.sub n) Nat.zero := Nat.sub_eq_zero_of_le l
      have e' : Eq (c.sub n.succ) Nat.zero := Nat.sub_eq_zero_of_le (Nat.le_succ_of_le l)
      Eq.subst (motive := fun k => Nat.le (c.mul (c.pow k)) ((c.pow (c.sub n)).mul n.succ)) e'.symm
        (Eq.subst (motive := fun k => Nat.le (c.mul Nat.one) ((c.pow k).mul n.succ)) e.symm
          (Nat.le_trans (Nat.le_of_eq (Nat.mul_one c)) (Nat.le_trans (Nat.le_succ_of_le l)
            (Nat.le_of_eq (Nat.one_mul n.succ).symm)))))

/-- `c ^ n c ^ (c - n) ≤ c ^ c n!` with a truncated difference. -/
theorem pow_mul_pow_sub_le (c n : Nat) :
    Nat.le ((c.pow n).mul (c.pow (c.sub n))) ((c.pow c).mul (factorial n)) :=
  Nat.rec (motive := fun n =>
      Nat.le ((c.pow n).mul (c.pow (c.sub n))) ((c.pow c).mul (factorial n)))
    (Nat.le_of_eq (Nat.mul_comm Nat.one (c.pow c)))
    (fun n ih =>
      have first : Nat.le (((c.pow n).mul c).mul (c.pow (c.sub n.succ)))
          ((c.pow n).mul ((c.pow (c.sub n)).mul n.succ)) :=
        Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc _ _ _))
          (Nat.mul_le_mul_left (c.pow n) (mul_pow_sub_le c n))
      have second : Nat.le ((c.pow n).mul ((c.pow (c.sub n)).mul n.succ))
          (((c.pow c).mul (factorial n)).mul n.succ) :=
        Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm) (Nat.mul_le_mul_right n.succ ih)
      have last : Eq (((c.pow c).mul (factorial n)).mul n.succ)
          ((c.pow c).mul (factorial n.succ)) :=
        (Nat.mul_assoc _ _ _).trans (congrArg (c.pow c).mul
          ((Nat.mul_comm (factorial n) n.succ).trans (factorial_succ n).symm))
      Nat.le_trans first (Nat.le_trans second (Nat.le_of_eq last))) n

private theorem factorial_pos (n : Nat) : Nat.lt Nat.zero (factorial n) :=
  Nat.zero_lt_succ (JetSeq.factorialPred n)

/-- The natural powers of a whole number, as ratios. -/
theorem pow_natDiv (b n : Nat) :
    Equivalent (ratios.pow (natDiv b Nat.one) n) (natDiv (b.pow n) Nat.one) :=
  Nat.rec (motive := fun n =>
      Equivalent (ratios.pow (natDiv b Nat.one) n) (natDiv (b.pow n) Nat.one))
    (equivalent_refl one)
    (fun n ih => equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _) ih)
      (equivalent_trans (FiniteRatio.natDiv_mul b (b.pow n) Nat.zero_lt_one Nat.zero_lt_one)
        (ratiosLaws.of_eq (congrArg (fun t => natDiv t Nat.one) (Nat.mul_comm b (b.pow n))))))
    n

/-! ### The series -/

/-- The coefficients `s k / k!`. -/
def divided (s : Nat → FiniteRatio) : Nat → FiniteRatio :=
  fun k => (s k).mul (natDiv Nat.one (factorial k))

/-- All terms of the sequence have absolute value at most one. -/
def Bounded (s : Nat → FiniteRatio) : Prop := ∀ k, Le (s k).abs one

/-- The termwise derivative of the series with coefficients `s k / k!` is the series with
coefficients `s (k + 1) / k!`. -/
theorem isDerivative_divided (s : Nat → FiniteRatio) :
    IsDerivative (divided (tail s)) (divided s) :=
  fun n =>
    have cancel : Equivalent ((natDiv n.succ Nat.one).mul (natDiv Nat.one (factorial n.succ)))
        (natDiv Nat.one (factorial n)) :=
      equivalent_trans (FiniteRatio.natDiv_mul n.succ Nat.one Nat.zero_lt_one
          (factorial_pos n.succ))
        ((FiniteRatio.natDiv_equivalent_iff (Arithmetic.mul_pos Nat.zero_lt_one
            (factorial_pos n.succ)) (factorial_pos n)).mpr
          ((congrArg (fun t => Nat.mul t (factorial n)) (Nat.mul_one n.succ)).trans
            ((factorial_succ n).symm.trans ((Nat.one_mul _).symm.trans (Nat.one_mul _).symm))))
    equivalent_symm (equivalent_trans (ratiosLaws.mul_left_comm _ _ _)
      (FiniteRatio.mul_congr (equivalent_refl _) cancel))

/-- The coefficients are at most `1 / k!` in absolute value. -/
theorem abs_divided_le {s : Nat → FiniteRatio} (h : Bounded s) (k : Nat) :
    Le (divided s k).abs (natDiv Nat.one (factorial k)) :=
  let r := natDiv Nat.one (factorial k)
  have hr : Le zero r := FiniteRatio.natDiv_nonneg _ _
  FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (FiniteRatio.abs_mul (s k) r))
    (FiniteRatio.le_congr (equivalent_refl _) (FiniteRatio.one_mul r)
      (FiniteRatio.mul_le_mul (h k) (FiniteRatio.le_of_equivalent (FiniteRatio.abs_of_nonneg hr))
        (FiniteRatio.abs_nonneg r) (FiniteRatio.le_of_lt FiniteRatio.zero_lt_one)))

/-- The bound `c ^ (c - n) / n!` of the terms after degree `n`, divided by `x ^ n`. -/
def dividedError (c n : Nat) : FiniteRatio := natDiv (c.pow (c.sub n)) (factorial n)

/-- For `b > 0` and `c = 2 b` the numbers `c ^ (c - n) / n!` bound the tails of the series with
coefficients `s k / k!` on `[-b, b]`. -/
theorem bounds_divided {s : Nat → FiniteRatio} (h : Bounded s) {b : Nat}
    (hb : Nat.lt Nat.zero b) :
    Bounds (divided s) (dividedError (b.mul Nat.one.succ)) (natDiv b Nat.one) where
  nonneg _ := FiniteRatio.natDiv_nonneg _ _
  step n :=
    let c := b.mul Nat.one.succ
    let P := c.pow (c.sub n.succ)
    let Q := c.pow (c.sub n)
    let F := factorial n.succ
    let X := natDiv P F
    have hF : Nat.lt Nat.zero F := factorial_pos n.succ
    have hP : Nat.lt Nat.zero P :=
      Nat.pow_pos (Arithmetic.mul_pos hb (Nat.zero_lt_succ Nat.one))
    have first : Le (divided s n.succ).abs X :=
      FiniteRatio.le_trans (abs_divided_le h n.succ)
        ((FiniteRatio.natDiv_le_iff hF hF).mpr (Nat.mul_le_mul_right F hP))
    have sum : Le ((divided s n.succ).abs.add X) (natDiv (Nat.one.succ.mul P) (Nat.one.mul F)) :=
      FiniteRatio.le_congr (equivalent_refl _)
        (equivalent_trans (prove rationalRing rationalRingLaws
            (.cons X (Variables.nil rationalRing)) (.add e0 e0) (.mul (.add .one .one) e0) rfl)
          (FiniteRatio.natDiv_mul Nat.one.succ P Nat.zero_lt_one hF))
        (FiniteRatio.add_le_add_right first X)
    have whole : Equivalent ((natDiv b Nat.one).mul (natDiv (Nat.one.succ.mul P) (Nat.one.mul F)))
        (natDiv (c.mul P) F) :=
      equivalent_trans (FiniteRatio.natDiv_mul b (Nat.one.succ.mul P) Nat.zero_lt_one
          (Arithmetic.mul_pos Nat.zero_lt_one hF))
        (ratiosLaws.of_eq (Eq.map₂ natDiv (Nat.mul_assoc b Nat.one.succ P).symm
          ((Nat.one_mul _).trans (Nat.one_mul F))))
    FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonneg_left
        (FiniteRatio.natDiv_nonneg _ _) sum)
      (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent whole)
        ((FiniteRatio.natDiv_le_iff hF (factorial_pos n)).mpr
          (Nat.le_trans (Nat.mul_le_mul_right (factorial n) (mul_pow_sub_le c n))
            (Nat.le_of_eq ((Nat.mul_assoc Q n.succ (factorial n)).trans
              (congrArg Q.mul (factorial_succ n).symm))))))

/-- `b ^ n` times the tail bound of order `n` is at most `c ^ c / 2 ^ n`, where `c = 2 b`. -/
theorem pow_mul_dividedError_le (b n : Nat) :
    let c := b.mul Nat.one.succ
    Le ((ratios.pow (natDiv b Nat.one) n).mul (dividedError c n))
      ((natDiv (c.pow c) Nat.one).mul (dyadic n)) :=
  let c := b.mul Nat.one.succ
  let Q := c.pow (c.sub n)
  let T := Nat.one.succ.pow n
  have one_pos : Nat.lt Nat.zero Nat.one := Nat.zero_lt_one
  have hF := factorial_pos n
  have hT : Nat.lt Nat.zero T := Nat.two_pow_pos n
  have left : Equivalent ((ratios.pow (natDiv b Nat.one) n).mul (dividedError c n))
      (natDiv ((b.pow n).mul Q) (Nat.one.mul (factorial n))) :=
    equivalent_trans (FiniteRatio.mul_congr (pow_natDiv b n) (equivalent_refl _))
      (FiniteRatio.natDiv_mul (b.pow n) Q one_pos hF)
  have right : Equivalent ((natDiv (c.pow c) Nat.one).mul (dyadic n))
      (natDiv ((c.pow c).mul Nat.one) (Nat.one.mul T)) :=
    FiniteRatio.natDiv_mul (c.pow c) Nat.one one_pos hT
  have cross : Nat.le (((b.pow n).mul Q).mul (Nat.one.mul T))
      (((c.pow c).mul Nat.one).mul (Nat.one.mul (factorial n))) :=
    have num : Eq (((b.pow n).mul Q).mul (Nat.one.mul T)) ((c.pow n).mul Q) :=
      (congrArg ((b.pow n).mul Q).mul (Nat.one_mul T)).trans
        ((Nat.mul_right_comm (b.pow n) Q T).trans
          (congrArg (fun t => Nat.mul t Q) (Nat.mul_pow b Nat.one.succ n).symm))
    have den : Eq (((c.pow c).mul Nat.one).mul (Nat.one.mul (factorial n)))
        ((c.pow c).mul (factorial n)) :=
      Eq.map₂ Nat.mul (Nat.mul_one (c.pow c)) (Nat.one_mul (factorial n))
    Nat.le_trans (Nat.le_of_eq num) (Nat.le_trans (pow_mul_pow_sub_le c n) (Nat.le_of_eq den.symm))
  FiniteRatio.le_congr (equivalent_symm left) (equivalent_symm right)
    ((FiniteRatio.natDiv_le_iff (Arithmetic.mul_pos one_pos hF)
      (Arithmetic.mul_pos one_pos hT)).mpr cross)

/-- The computable tail bound of the series with coefficients `s k / k!` on `[-b, b]`, for a
natural number `b > 0`. With `c = 2 b` the order for `ε` is the least `n` with
`c ^ c / ε ≤ 2 ^ n`. -/
def dividedTail {s : Nat → FiniteRatio} (h : Bounded s) {b : Nat} (hb : Nat.lt Nat.zero b) :
    TailBound (divided s) (natDiv b Nat.one) where
  error := dividedError (b.mul Nat.one.succ)
  bounds := bounds_divided h hb
  stage ε := FiniteRatio.ceilLog2
    ((natDiv ((b.mul Nat.one.succ).pow (b.mul Nat.one.succ)) Nat.one).mul ε.inv)
  small _ hε := FiniteRatio.le_trans (pow_mul_dividedError_le b _)
    (FiniteRatio.mul_dyadic_ceilLog2_le _ hε)

/-! ### The functions on rational intervals -/

/-- A power of two that bounds the absolute values on `D`. -/
def reach (D : RatioInterval) : Nat :=
  Nat.one.succ.pow (FiniteRatio.ceilLog2 (magnitude D))

/-- The power of two is positive. -/
theorem reach_pos (D : RatioInterval) : Nat.lt Nat.zero (reach D) := Nat.two_pow_pos _

/-- All points of `D` have absolute value at most the chosen power of two. -/
theorem magnitude_le_reach (D : RatioInterval) : Le (magnitude D) (natDiv (reach D) Nat.one) :=
  FiniteRatio.le_twoPow_ceilLog2 (magnitude D)

/-- The function `x ↦ Σ s k x ^ k / k!`, for `|s k| ≤ 1`, as a stream extension on an arbitrary
rational interval. -/
def dividedExtension {s : Nat → FiniteRatio} (h : Bounded s) (D : RatioInterval) :
    Integral.StreamExtension D :=
  streamExtension (dividedTail h (reach_pos D)) D (magnitude_le_reach D)

/-- The values at overlapping intervals overlap at every order, whatever the two domains are. In
particular the value at a rational point does not depend on the domain. -/
theorem overlap_dividedExtension {s : Nat → FiniteRatio} (h : Bounded s) (D E : RatioInterval)
    {I J : RatioInterval} (g : Overlap I J) (n : Nat) :
    Overlap (((dividedExtension h D).map n).toFun I) (((dividedExtension h E).map n).toFun J) :=
  overlap_streamExtension _ _ (magnitude_le_reach D) (magnitude_le_reach E) g n

/-- The function `Σ s k x ^ k / k!` is a primitive of `Σ s (k + 1) x ^ k / k!`: for rational
`x ≤ y` the difference of its values overlaps `y - x` times the value of the second function on
`[x, y]`, at every level. On a part of `D` outside `E` the second function is read outside its
domain, where no width is promised. -/
theorem primitive_dividedExtension {s : Nat → FiniteRatio} (h : Bounded s)
    (h' : Bounded (tail s)) (D E : RatioInterval) :
    (dividedExtension h' E).Primitive (dividedExtension h D).value D :=
  primitive_streamExtension (isDerivative_divided s) _ _ (magnitude_le_reach D)
    (magnitude_le_reach E)

/-- Every partial sum of order at least `n` at a point of `I` lies in the value of order `n` at
`I`. -/
theorem partialSum_mem_dividedExtension {s : Nat → FiniteRatio} (h : Bounded s)
    {D I : RatioInterval} (o : RatioInterval.Ordered I) (g : Inside I D) {x : FiniteRatio}
    (hx : RatioInterval.Mem x I) {n m : Nat} (l : Nat.le n m) :
    RatioInterval.Mem (partialSum (divided s) m x) (((dividedExtension h D).map n).toFun I) :=
  partialSum_mem_streamExtension _ (magnitude_le_reach D) o g hx l

end Omega.PowerSeries
