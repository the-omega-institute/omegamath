/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Elementary.Composition
public import OmegaMath.Calculus.Integral.Stream.Between
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Bisection
public import OmegaMath.Arithmetic.RatioInterval.Margin

/-!
Omega original.

Computed ranges. Halving `D` level by level and joining the interval values of a function on the
`2 ^ k` pieces gives an interval that contains all its values. For a stream extension this interval
comes as close as wanted to every interval that contains the values, when `k` grows. One interval
value on the whole of `D` does not have this property: it may be much wider than the range.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open FiniteRatio (Le Lt Equivalent zero dyadic)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Same Inside Ordered Overlap point inside_trans inside_refl widen)
open RatioInterval (lowerHalf upperHalf midpoint_between)
open RatioInterval.Sequence (left_inside right_inside)

variable {D E K : RatioInterval}

/-- The smallest interval that contains the values of `f` on the `2 ^ k` pieces of `I`. -/
def refine (f : RatioInterval → RatioInterval) (k : Nat) : RatioInterval → RatioInterval :=
  Nat.rec (motive := fun _ => RatioInterval → RatioInterval) f
    (fun _ r I => span (r (lowerHalf I)) (r (upperHalf I))) k

/-- The lower half of an ordered interval is ordered and lies inside it. -/
theorem lowerHalf_inside {I : RatioInterval} (o : Ordered I) :
    And (Ordered (lowerHalf I)) (Inside (lowerHalf I) I) :=
  have b := midpoint_between o
  And.intro b.left (And.intro (FiniteRatio.le_refl _) b.right)

/-- The upper half of an ordered interval is ordered and lies inside it. -/
theorem upperHalf_inside {I : RatioInterval} (o : Ordered I) :
    And (Ordered (upperHalf I)) (Inside (upperHalf I) I) :=
  have b := midpoint_between o
  And.intro b.right (And.intro b.left (FiniteRatio.le_refl _))

/-- Every rational point of `I` lies in a piece whose value lies inside the joined interval. -/
theorem exists_piece (f : RatioInterval → RatioInterval) (k : Nat) :
    ∀ I, Ordered I → ∀ x, Inside (point x) I →
      Exists (fun P => And (And (Ordered P) (Inside P I))
        (And (Inside (point x) P) (Inside (f P) (refine f k I)))) :=
  Nat.rec (motive := fun k => ∀ I, Ordered I → ∀ x, Inside (point x) I →
      Exists (fun P => And (And (Ordered P) (Inside P I))
        (And (Inside (point x) P) (Inside (f P) (refine f k I)))))
    (fun I o _ hx => Exists.intro I
      (And.intro (And.intro o (inside_refl I)) (And.intro hx (inside_refl _))))
    (fun k ih I o x hx =>
      have parts := span_inside_iff.mp
        (inside_refl (span (refine f k (lowerHalf I)) (refine f k (upperHalf I))))
      have from_half {H : RatioInterval} (h : And (Ordered H) (Inside H I))
          (i : Inside (point x) H) (r : Inside (refine f k H) (refine f k.succ I)) :
          Exists (fun P => And (And (Ordered P) (Inside P I))
            (And (Inside (point x) P) (Inside (f P) (refine f k.succ I)))) :=
        (ih H h.left x i).elim (fun P hP => Exists.intro P
          (And.intro (And.intro hP.left.left (inside_trans hP.left.right h.right))
            (And.intro hP.right.left (inside_trans hP.right.right r))))
      (FiniteRatio.le_total x I.midpoint).elim
        (fun l => from_half (lowerHalf_inside o) (And.intro hx.left l) parts.left)
        (fun l => from_half (upperHalf_inside o) (And.intro l hx.right) parts.right)) k

/-- Half of a number times `2 ^ -k` is the number times `2 ^ -(k + 1)`. -/
theorem half_mul_dyadic (w : FiniteRatio) (k : Nat) :
    Equivalent (w.half.mul (dyadic k)) (w.mul (dyadic k.succ)) :=
  equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _)
      (equivalent_symm (FiniteRatio.dyadic_add_self k)))
    (equivalent_trans (rationalRingLaws.mul_add _ _ _)
      (equivalent_trans (equivalent_symm (rationalRingLaws.add_mul _ _ _))
        (FiniteRatio.mul_congr (FiniteRatio.half_add_half w) (equivalent_refl _))))

/-- If the values on all pieces of width at most `2 ^ -k` times the width of `I` lie in `T`, the
joined interval lies in `T`. -/
theorem refine_inside (f : RatioInterval → RatioInterval) (T : RatioInterval) (k : Nat) :
    ∀ I, Ordered I → (∀ P, Ordered P → Inside P I → Le P.width (I.width.mul (dyadic k)) →
      Inside (f P) T) → Inside (refine f k I) T :=
  Nat.rec (motive := fun k => ∀ I, Ordered I → (∀ P, Ordered P → Inside P I →
      Le P.width (I.width.mul (dyadic k)) → Inside (f P) T) → Inside (refine f k I) T)
    (fun I o h => h I o (inside_refl I) (FiniteRatio.le_of_equivalent (equivalent_symm
      (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _) FiniteRatio.dyadic_zero)
        (rationalRingLaws.mul_one _)))))
    (fun k ih I o h =>
      have half {H : RatioInterval} (hH : And (Ordered H) (Inside H I))
          (w : Equivalent H.width I.width.half) : Inside (refine f k H) T :=
        ih H hH.left (fun P oP iP lP => h P oP (inside_trans iP hH.right)
          (FiniteRatio.le_trans lP (FiniteRatio.le_of_equivalent
            (equivalent_trans (FiniteRatio.mul_congr w (equivalent_refl _))
              (half_mul_dyadic I.width k)))))
      span_inside_iff.mpr (And.intro
        (half (lowerHalf_inside o) (RatioInterval.width_lowerHalf I))
        (half (upperHalf_inside o) (RatioInterval.width_upperHalf I)))) k

/-- The joined interval of an ordered interval is ordered, if the function has ordered values on the
ordered intervals inside it. -/
theorem ordered_refine (f : RatioInterval → RatioInterval) (k : Nat) :
    ∀ I, Ordered I → (∀ P, Ordered P → Inside P I → Ordered (f P)) → Ordered (refine f k I) :=
  Nat.rec (motive := fun k => ∀ I, Ordered I → (∀ P, Ordered P → Inside P I → Ordered (f P)) →
      Ordered (refine f k I))
    (fun I o h => h I o (inside_refl I))
    (fun _ ih I o h => ordered_span _ (ih (lowerHalf I) (lowerHalf_inside o).left
      (fun P oP iP => h P oP (inside_trans iP (lowerHalf_inside o).right)))) k

/-- An interval that overlaps `J` and has width at most `ε` lies inside `J` widened by `ε`. -/
theorem inside_widen_of_overlap {I J : RatioInterval} {ε : FiniteRatio} (h : Overlap I J)
    (w : Le I.width ε) : Inside I (widen J ε) :=
  have reach : Le I.upper (I.lower.add ε) := FiniteRatio.sub_le_iff_le_add.mp w
  And.intro
    (FiniteRatio.sub_le_iff_le_add.mpr (FiniteRatio.le_trans h.right
      (FiniteRatio.le_trans reach (FiniteRatio.le_of_equivalent (rationalRingLaws.add_comm _ _)))))
    (FiniteRatio.le_trans reach (FiniteRatio.add_le_add_right h.left ε))

namespace StreamExtension

/-- The computed range of a stream extension at level `k`: the smallest interval that contains the
values of map `k` on the `2 ^ k` pieces of `D`. -/
def range (F : StreamExtension D) (k : Nat) : RatioInterval := refine (F.map k).toFun k D

/-- The computed range is ordered. -/
theorem ordered_range (F : StreamExtension D) (k : Nat) (o : Ordered D) : Ordered (F.range k) :=
  ordered_refine _ k D o (F.map k).ordered

/-- The values of `F` at the rational points of `D` lie in the computed range of every level. -/
theorem staysIn_range (F : StreamExtension D) (k : Nat) (o : Ordered D) :
    F.StaysIn D (F.range k) :=
  fun x hx n => (exists_piece (F.map k).toFun k D o x hx).elim (fun _ hP =>
    F.staysIn_of_level hP.left.right k hP.right.right x hP.right.left n)

/-- If the values of map `k` at the rational points of `D` overlap `J`, and map `k` sends every
piece of width at most `2 ^ -k` times the width of `D` to an interval of width at most `ε`, then the
computed range of level `k` lies inside `J` widened by `ε`. -/
theorem range_inside_widen (F : StreamExtension D) (k : Nat) (o : Ordered D) {J : RatioInterval}
    {ε : FiniteRatio} (s : ∀ x, Inside (point x) D → Overlap (F.value x k) J)
    (w : ∀ P, Ordered P → Inside P D → Le P.width (D.width.mul (dyadic k)) →
      Le ((F.map k).toFun P).width ε) : Inside (F.range k) (widen J ε) :=
  refine_inside (F.map k).toFun _ k D o (fun P oP iP lP =>
    have hx := inside_trans (left_inside oP) iP
    inside_widen_of_overlap (RatioInterval.Sequence.overlap_mono (s P.lower hx)
      ((F.map k).inside (point P.lower) P (RatioInterval.ordered_point _) (left_inside oP) iP)
      (inside_refl J)) (w P oP iP lP))

/-- A level from which on the pieces of `D` are so short that the values on them have width at most
`ε`. -/
def rangeLevel (F : StreamExtension D) (ε : FiniteRatio) : Nat :=
  Nat.max (F.stage ε) (FiniteRatio.ceilLog2 (D.width.mul (F.precision ε).inv))

/-- From the computed level on, the computed range lies inside every interval that contains the
values of `F` on `D`, widened by `ε`. -/
theorem range_inside (F : StreamExtension D) (o : Ordered D) {J : RatioInterval}
    (s : F.StaysIn D J) {ε : FiniteRatio} (hε : Lt zero ε) {k : Nat}
    (l : Nat.le (F.rangeLevel ε) k) : Inside (F.range k) (widen J ε) :=
  F.range_inside_widen k o (fun x hx => s x hx k) (fun P oP iP lP =>
    F.narrow ε P k hε oP iP
      (FiniteRatio.le_trans lP (FiniteRatio.le_trans
        (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.sub_nonneg_iff.mpr o)
          (FiniteRatio.dyadic_le_iff.mpr (Nat.le_trans (Nat.le_max_right _ _) l)))
        (FiniteRatio.mul_dyadic_ceilLog2_le D.width (F.precision_pos ε hε))))
      (Nat.le_trans (Nat.le_max_left _ _) l))

end StreamExtension

end Omega.Integral
