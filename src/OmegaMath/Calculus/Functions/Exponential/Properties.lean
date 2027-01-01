/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RatioInterval.Range
public import OmegaMath.Calculus.Functions.Exponential.Addition

/-!
Omega original.

The exponential function is positive, with a computed positive lower bound of its value at a
rational point and a computed level from which on the intervals stay above this bound. The cosine is
even and the sine is odd.
-/

noncomputable section

@[expose] public section

namespace Omega.PowerSeries

open Omega.Polynomial (Variables prove e0 e1)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Same Inside Ordered Overlap Mem point inside_refl)

/-! ### Positivity -/

/-- If the coefficients are nonnegative and `x ≥ 0`, every partial sum is at least the first
coefficient. -/
theorem first_le_partialSum {a : Nat → FiniteRatio} (h : ∀ k, Le zero (a k)) {x : FiniteRatio}
    (hx : Le zero x) (n : Nat) : Le (a Nat.zero) (partialSum a n x) :=
  have more {c d : FiniteRatio} (hd : Le zero d) : Le c (c.add d) :=
    FiniteRatio.le_congr (rationalRingLaws.add_zero c) (equivalent_refl _)
      (FiniteRatio.add_le_add_left hd c)
  Nat.rec (motive := fun n => ∀ a : Nat → FiniteRatio, (∀ k, Le zero (a k)) →
      Le (a Nat.zero) (partialSum a n x))
    (fun _ _ => more (FiniteRatio.ge_of_equivalent (FiniteRatio.mul_zero x)))
    (fun _ ih a h => more (FiniteRatio.mul_nonneg hx
      (FiniteRatio.le_trans (h Nat.one) (ih (tail a) (fun k => h k.succ))))) n a h

/-- For `x ≥ 0` every partial sum of the exponential series is at least one. -/
theorem one_le_partialSum_exp {x : FiniteRatio} (hx : Le zero x) (n : Nat) :
    Le one (partialSum (divided ones) n x) :=
  FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent (FiniteRatio.one_mul _))
    (first_le_partialSum (fun _ => FiniteRatio.mul_nonneg
      (FiniteRatio.le_of_lt FiniteRatio.zero_lt_one) (FiniteRatio.natDiv_nonneg _ _)) hx n)

/-- The magnitude of the first interval for `exp(-x)`. -/
def expCeiling (x : FiniteRatio) : FiniteRatio :=
  ((exp (point x.neg)).value x.neg Nat.zero).magnitude

/-- A positive lower bound of `exp x`: half the reciprocal of the upper bound of `exp(-x)`. -/
def expFloor (x : FiniteRatio) : FiniteRatio := ((expCeiling x).add (expCeiling x)).inv

/-- A level from which on the intervals for `exp x` lie above the lower bound. -/
def expLevel (D : RatioInterval) (x : FiniteRatio) : Nat :=
  Nat.max ((exp D).stage (expFloor x)) ((exp (point x.neg)).stage (expFloor x))

private theorem one_le_expCeiling (x : FiniteRatio) : Le one (expCeiling x) :=
  let J := (exp (point x.neg)).value x.neg Nat.zero
  have upper : Le one J.upper :=
    FiniteRatio.le_congr (equivalent_trans (rationalRingLaws.add_zero _)
        (FiniteRatio.one_mul one)) (equivalent_refl _)
      (FiniteRatio.add_le_add_left (FiniteRatio.natDiv_nonneg _ _) (divided ones Nat.zero))
  FiniteRatio.le_trans upper
    (FiniteRatio.le_trans (FiniteRatio.le_abs_self J.upper)
      (FiniteRatio.le_max_right J.lower.abs J.upper.abs))

private theorem above_of_narrow {I : RatioInterval} (o : Ordered I) {p δ : FiniteRatio}
    (hp : Mem p I) (w : Le I.width δ) (h : Le (δ.add δ) p) : Le δ I.lower :=
  have top : Le p (I.lower.add δ) :=
    FiniteRatio.le_trans ((RatioInterval.mem_iff_of_ordered o).mp hp).right
      (FiniteRatio.le_congr (equivalent_trans (rationalRingLaws.add_comm _ _)
          (FiniteRatio.sub_add_cancel I.upper I.lower)) (equivalent_refl _)
        (FiniteRatio.add_le_add_left w I.lower))
  FiniteRatio.le_of_add_le_add_right (FiniteRatio.le_trans h top)

/-- The exponential function is positive: for every rational `x` in `D` the number `expFloor x` is
positive, and from level `expLevel D x` on it is at most the lower end of the interval for
`exp x`. -/
theorem exp_pos {D : RatioInterval} {x : FiniteRatio} (hx : Inside (point x) D) :
    And (Lt zero (expFloor x)) (∀ n, Nat.le (expLevel D x) n →
      Le (expFloor x) ((exp D).value x n).lower) :=
  let K := expCeiling x
  let δ := expFloor x
  let F := exp (point x.neg)
  have hy : Inside (point x.neg) (point x.neg) := inside_refl _
  have hK : Le one K := one_le_expCeiling x
  have pK : Lt zero K := FiniteRatio.lt_of_lt_of_le FiniteRatio.zero_lt_one hK
  have pK2 : Lt zero (K.add K) := FiniteRatio.lt_of_lt_of_le pK
    (FiniteRatio.le_congr (rationalRingLaws.add_zero K) (equivalent_refl _)
      (FiniteRatio.add_le_add_left (FiniteRatio.le_of_lt pK) K))
  have hδ : Lt zero δ := (FiniteRatio.inv_pos_iff).mpr pK2
  have unit : Equivalent ((δ.add δ).mul K) one :=
    equivalent_trans (prove rationalRing rationalRingLaws
      (.cons δ (.cons K (Variables.nil rationalRing)))
      (.mul (.add e0 e0) e1) (.mul (.add e1 e1) e0) rfl)
      (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos pK2))
  have twice : Le zero (δ.add δ) := FiniteRatio.le_congr (rationalRingLaws.add_zero zero)
    (equivalent_refl _) (FiniteRatio.add_le_add (FiniteRatio.le_of_lt hδ)
      (FiniteRatio.le_of_lt hδ))
  have below_one : Le (δ.add δ) one :=
    FiniteRatio.le_congr (rationalRingLaws.mul_one _) unit
      (FiniteRatio.mul_le_mul_of_nonneg_left twice hK)
  And.intro hδ (fun n hn =>
    have oI := (exp D).ordered_value hx n
    have oJ := F.ordered_value hy n
    have wI : Le ((exp D).value x n).width δ := FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
      ((exp D).modulus_value hx δ hδ n (Nat.le_trans (Nat.le_max_left _ _) hn))
    have wJ : Le (F.value x.neg n).width δ := FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
      (F.modulus_value hy δ hδ n (Nat.le_trans (Nat.le_max_right _ _) hn))
    (FiniteRatio.le_total zero x).elim
      (fun sign => above_of_narrow oI
        (partialSum_mem_dividedExtension bounded_ones (RatioInterval.ordered_point x) hx
          (RatioInterval.mem_point x) (Nat.le_refl n)) wI
        (FiniteRatio.le_trans below_one (one_le_partialSum_exp sign n)))
      (fun sign =>
        have low : Le δ (F.value x.neg n).lower := above_of_narrow oJ
          (partialSum_mem_dividedExtension bounded_ones (RatioInterval.ordered_point x.neg) hy
            (RatioInterval.mem_point x.neg) (Nat.le_refl n)) wJ
          (FiniteRatio.le_trans below_one
            (one_le_partialSum_exp (FiniteRatio.neg_nonneg sign) n))
        have r := exp_mul_exp_neg hx hy n
        ((RatioInterval.mul_range _ _ one).mp (And.intro r.right r.left)).elim (fun p hp =>
          hp.elim (fun q hq =>
            have bq := (RatioInterval.mem_iff_of_ordered oJ).mp hq.right.left
            have pq : Lt zero q := FiniteRatio.lt_of_lt_of_le hδ (FiniteRatio.le_trans low bq.left)
            have top : Le q K := FiniteRatio.le_trans bq.right
              (FiniteRatio.le_trans (F.nested_value hy Nat.zero n (Nat.zero_le n)).right
                (FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
                  (FiniteRatio.le_max_right _ _)))
            have pp : Le zero p := (FiniteRatio.le_total zero p).elim (fun h => h)
              (fun h => False.elim (FiniteRatio.lt_iff_not_le.mp FiniteRatio.zero_lt_one
                (FiniteRatio.le_congr (equivalent_symm hq.right.right) (FiniteRatio.zero_mul q)
                  (FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.le_of_lt pq) h))))
            above_of_narrow oI hq.left wI
              (FiniteRatio.le_of_mul_le_mul_left pK (FiniteRatio.le_congr
                (equivalent_symm (equivalent_trans (FiniteRatio.mul_comm _ _) unit))
                (FiniteRatio.mul_comm p K)
                (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent hq.right.right)
                  (FiniteRatio.mul_le_mul_of_nonneg_left pp top))))))))

/-! ### Parity -/

/-- The sequence `1, -1, 1, -1, ...`. -/
def alternating : Nat → FiniteRatio :=
  Nat.rec (motive := fun _ => FiniteRatio) one (fun _ sign => sign.neg)

/-- Reflecting the argument changes the sign of the coefficients of odd degree. -/
theorem enclosure_reflected (a e : Nat → FiniteRatio) (I : RatioInterval) (n : Nat) :
    Same (enclosure a e I.neg n) (enclosure (fun k => (alternating k).mul (a k)) e I n) :=
  Nat.rec (motive := fun n => ∀ a e : Nat → FiniteRatio,
      Same (enclosure a e I.neg n) (enclosure (fun k => (alternating k).mul (a k)) e I n))
    (fun a _ => RatioInterval.add_congr (RatioInterval.Sequence.point_congr
      (equivalent_symm (FiniteRatio.one_mul (a Nat.zero)))) (RatioInterval.same_refl _))
    (fun n ih a e => RatioInterval.add_congr
      (RatioInterval.Sequence.point_congr (equivalent_symm (FiniteRatio.one_mul (a Nat.zero))))
      (RatioInterval.same_trans
        (RatioInterval.mul_congr (RatioInterval.same_refl _) (ih (tail a) (tail e)))
        (RatioInterval.same_trans (RatioInterval.neg_mul _ _)
          (RatioInterval.same_trans (RatioInterval.same_symm (RatioInterval.mul_neg _ _))
            (RatioInterval.mul_congr (RatioInterval.same_refl I)
              (RatioInterval.same_trans
                (RatioInterval.same_symm
                  (enclosure_neg (fun k => (alternating k).mul (tail a k)) (tail e) I n))
                (enclosure_congr (fun k => equivalent_symm
                  (FiniteRatio.neg_mul (alternating k) (tail a k))) (tail e) I n)))))))
    n a e

private theorem alternating_signs (k : Nat) :
    And (Equivalent ((alternating k).mul (cosSigns k)) (cosSigns k))
      (Equivalent ((alternating k).mul (sinSigns k)) (sinSigns k).neg) :=
  have both (a b : FiniteRatio) : Equivalent (a.neg.mul b.neg) (a.mul b) :=
    prove rationalRing rationalRingLaws (.cons a (.cons b (Variables.nil rationalRing)))
      (.mul (.neg e0) (.neg e1)) (.mul e0 e1) rfl
  Nat.rec (motive := fun k =>
      And (Equivalent ((alternating k).mul (cosSigns k)) (cosSigns k))
        (Equivalent ((alternating k).mul (sinSigns k)) (sinSigns k).neg))
    (And.intro (FiniteRatio.one_mul one) (FiniteRatio.mul_zero one))
    (fun k ih => And.intro
      (equivalent_trans (both (alternating k) (sinSigns k)) ih.right)
      (equivalent_trans (FiniteRatio.neg_mul (alternating k) (cosSigns k))
        (FiniteRatio.neg_congr ih.left))) k

/-- `cos(-x) = cos(x)`: the values of the cosine at `I` and at `J` overlap at every level if `I`
overlaps the reflection of `J`, whatever the two domains are. -/
theorem overlap_cos_neg (D E : RatioInterval) {I J : RatioInterval} (h : Overlap I J.neg)
    (n : Nat) : Overlap (((cos D).map n).toFun I) (((cos E).map n).toFun J) :=
  RatioInterval.overlap_congr (RatioInterval.same_refl _)
    (RatioInterval.same_trans (enclosure_reflected _ _ J n)
      (enclosure_congr (fun k => equivalent_trans
        (equivalent_symm (rationalRingLaws.mul_assoc _ _ _))
        (FiniteRatio.mul_congr (alternating_signs k).left (equivalent_refl _))) _ J n))
    (overlap_cos D E h n)

/-- `sin(-x) = -sin(x)`: the value of the sine at `I` and the opposite of its value at `J` overlap
at every level if `I` overlaps the reflection of `J`, whatever the two domains are. -/
theorem overlap_sin_neg (D E : RatioInterval) {I J : RatioInterval} (h : Overlap I J.neg)
    (n : Nat) : Overlap (((sin D).map n).toFun I) (((sin E).map n).toFun J).neg :=
  RatioInterval.overlap_congr (RatioInterval.same_refl _)
    (RatioInterval.same_trans (enclosure_reflected _ _ J n)
      (RatioInterval.same_trans
        (enclosure_congr (fun k => equivalent_trans
          (equivalent_symm (rationalRingLaws.mul_assoc _ _ _))
          (equivalent_trans (FiniteRatio.mul_congr (alternating_signs k).right
            (equivalent_refl _)) (FiniteRatio.neg_mul _ _))) _ J n)
        (enclosure_neg (divided sinSigns) _ J n)))
    (overlap_sin D E h n)

end Omega.PowerSeries
