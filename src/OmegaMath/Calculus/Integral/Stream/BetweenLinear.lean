/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Stream.Between

/-!
Omega original.

Linearity and monotonicity of the integral between endpoints that are given by interval sequences.
The enclosures of the integral of a sum lie inside the sum of the enclosures, and the enclosures of
the integral of a rational multiple equal the multiple of the enclosures. As everywhere for these
integrals, an endpoint outside `D` is first moved to the nearest point of `D`.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral.StreamExtension

open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Same Inside Ordered point sum inside_trans inside_refl inside_of_same)
open RatioInterval (same_refl same_symm same_trans)
open RatioInterval.Sequence (Convergent IsDyadic Nested const sample shift)
open RatioInterval.Sequence (left_inside right_inside)

variable {D : RatioInterval}

/-! ### Linearity -/

/-- At every level the indefinite integral of a sum lies inside the sum of the indefinite
integrals. -/
theorem accumulated_add_inside (F G : StreamExtension D) (n : Nat) (J : RatioInterval) :
    Inside ((F.add G).accumulated n J) ((F.accumulated n J).add (G.accumulated n J)) :=
  inside_trans (RatioInterval.sum_inside _ (fun _ _ => RatioInterval.mul_add_inside _ _ _))
    (inside_of_same (RatioInterval.sum_add _ _ _))

/-- At every level the indefinite integral of the multiple by `c`, of either sign, equals the
multiple of the indefinite integral. -/
theorem accumulated_smul (c : FiniteRatio) (F : StreamExtension D) (n : Nat) (J : RatioInterval) :
    Same ((F.smul c).accumulated n J) ((point c).mul (F.accumulated n J)) :=
  same_trans (RatioInterval.sum_congr _ (fun _ _ =>
      same_trans (same_symm (RatioInterval.mul_assoc _ _ _))
        (same_trans (RatioInterval.mul_congr (RatioInterval.mul_comm _ _) (same_refl _))
          (RatioInterval.mul_assoc _ _ _))))
    (same_symm (RatioInterval.point_mul_sum c _ (fun _ _ => RatioInterval.ordered_mul _ _)))

/-- At every level the enclosure of the integral of a sum from `x` to `y` lies inside the sum of the
enclosures. -/
theorem between_add_inside (F G : StreamExtension D) (x y : Nat → RatioInterval) (n : Nat) :
    Inside ((F.add G).between x y n) ((F.between x y n).add (G.between x y n)) :=
  inside_trans (RatioInterval.inside_add (F.accumulated_add_inside G n _)
      (RatioInterval.inside_neg_iff.mpr (F.accumulated_add_inside G n _)))
    (inside_of_same (difference_add _ _ _ _))

/-- At every level the enclosure of the integral of the multiple by `c` from `x` to `y` equals the
multiple of the enclosure. -/
theorem between_smul (c : FiniteRatio) (F : StreamExtension D) (x y : Nat → RatioInterval)
    (n : Nat) : Same ((F.smul c).between x y n) ((point c).mul (F.between x y n)) :=
  have order (z : Nat → RatioInterval) : Ordered (F.accumulated n (clamped D z n)) :=
    RatioInterval.ordered_sum _ (fun _ _ => RatioInterval.ordered_mul _ _)
  same_trans (RatioInterval.add_congr (F.accumulated_smul c n _) (same_trans
      (RatioInterval.neg_congr (same_trans (F.accumulated_smul c n _) (RatioInterval.mul_comm _ _)))
      (same_trans (same_symm (RatioInterval.neg_mul _ _)) (RatioInterval.mul_comm _ _))))
    (same_symm (RatioInterval.point_mul_add c (order y)
      ((RatioInterval.ordered_neg_iff _).mpr (order x))))

/-- Let the endpoints of `D` be in order, and let `x` and `y` be ordered nested sequences with
widths at most `2 ^ -k`. The integral of a sum from `x` to `y` overlaps the sum of the integrals,
both read one level later, and that sum is again an ordered nested sequence with widths at most
`2 ^ -k`. -/
theorem integralBetween_sum (F G : StreamExtension D) (oD : Ordered D) {x y : Nat → RatioInterval}
    (cx : IsDyadic x) (cy : IsDyadic y) :
    let total := RatioInterval.Sequence.add (sample (shift Nat.one) (F.integralBetween x y))
      (sample (shift Nat.one) (G.integralBetween x y))
    And (IsDyadic total)
      (RatioInterval.Sequence.Overlap ((F.add G).integralBetween x y) total) :=
  have nF := (F.convergent_between oD cx cy).nested
  have nG := (G.convergent_between oD cx cy).nested
  have cS := (F.add G).convergent_between oD cx cy
  have all : ∀ n i j : Nat, RatioInterval.Overlap ((F.add G).between x y n)
      ((F.between x y i).add (G.between x y j)) := fun n i j =>
    let M := Nat.max n (Nat.max i j)
    RatioInterval.Sequence.overlap_mono
      (RatioInterval.overlap_of_inside (cS.ordered M) (inside_refl _)
        (F.between_add_inside G x y M))
      (cS.nested n M (Nat.le_max_left _ _))
      (RatioInterval.inside_add
        (nF i M (Nat.le_trans (Nat.le_max_left i j) (Nat.le_max_right n _)))
        (nG j M (Nat.le_trans (Nat.le_max_right i j) (Nat.le_max_right n _))))
  And.intro (RatioInterval.Sequence.isDyadic_add (F.isDyadic_integralBetween oD cx cy)
    (G.isDyadic_integralBetween oD cx cy)) (fun _ => all _ _ _)

/-- Let the endpoints of `D` be in order, and let `x` and `y` be ordered nested sequences with
widths at most `2 ^ -k`. The integral from `x` to `y` of the multiple of a stream extension by a
rational number `c`, of either sign, overlaps the multiple of its integral by `c`. -/
theorem integralBetween_smul (c : FiniteRatio) (F : StreamExtension D) (oD : Ordered D)
    {x y : Nat → RatioInterval} (cx : IsDyadic x) (cy : IsDyadic y) :
    RatioInterval.Sequence.Overlap ((F.smul c).integralBetween x y)
      (RatioInterval.Sequence.mul (const c) (F.integralBetween x y)) :=
  have cF := F.convergent_between oD cx cy
  have cS := (F.smul c).convergent_between oD cx cy
  RatioInterval.Sequence.overlap_sample (I := (F.smul c).between x y)
    (J := RatioInterval.Sequence.mul (const c) (F.between x y)) cS.nested
    (fun _ m l => RatioInterval.mul_inside (RatioInterval.ordered_point c) (cF.ordered m)
      (inside_refl _) (cF.nested _ m l))
    (fun n => RatioInterval.overlap_of_inside (cS.ordered n) (inside_refl _)
      (inside_of_same (F.between_smul c x y n))) (F.smul c).betweenLevel F.betweenLevel

/-! ### Monotonicity -/

/-- Monotonicity. Let the endpoints of `D` be in order, and let `x` and `y` be ordered nested
sequences with widths at most `2 ^ -k`. Let `x` be at most `y`, and let the values of `F` be at most
those of `G` at the rational points of `D`, where one sequence is at most another if at every level
the lower endpoint of the first is at most the upper endpoint of the second. Then the lower endpoint
of every enclosure of the integral of `F` from `x` to `y` is at most the upper endpoint of every
enclosure of that of `G`. -/
theorem lower_le_upper_between (F G : StreamExtension D) (oD : Ordered D)
    (h : ∀ p, Inside (point p) D → ∀ n, Le (F.value p n).lower (G.value p n).upper)
    {x y : Nat → RatioInterval} (cx : IsDyadic x) (cy : IsDyadic y)
    (l : ∀ n, Le (x n).lower (y n).upper) (n m : Nat) :
    Le (F.between x y n).lower (G.between x y m).upper :=
  let u := clamped D x
  let v := clamped D y
  have level (n : Nat) : Le (F.between x y n).lower (G.between x y n).upper :=
    let p := (u n).lower
    let q := (v n).upper
    have hp : Inside (point p) (u n) := left_inside ((isDyadic_clamped cx).ordered n)
    have hq : Inside (point q) (v n) := right_inside ((isDyadic_clamped cy).ordered n)
    have pD := inside_trans hp (clamped_inside oD x n)
    have qD := inside_trans hq (clamped_inside oD y n)
    have pq : Le p q := clamp_mono D (l n)
    have whole : Inside ⟨p, q⟩ D := And.intro pD.left qD.right
    let d (A : StreamExtension D) := RatioInterval.Sequence.add (A.indefinite.value q)
      (RatioInterval.Sequence.neg (A.indefinite.value p))
    have nested (A : StreamExtension D) : Nested (d A) :=
      ((A.indefinite.convergent_value qD).add (A.indefinite.convergent_value pD).neg).nested
    have part (A : StreamExtension D) : Inside (d A n) (A.between x y n) :=
      RatioInterval.inside_add
        ((A.indefinite.map n).inside _ _ (RatioInterval.ordered_point q) hq
          (clamped_inside oD y n))
        (RatioInterval.inside_neg_iff.mpr ((A.indefinite.map n).inside _ _
          (RatioInterval.ordered_point p) hp (clamped_inside oD x n)))
    have cG := G.convergent_enclosure pq whole
    have first := RatioInterval.Sequence.order_trans_of_convergent (nested F)
      (F.convergent_enclosure pq whole) cG.nested
      (fun k => (F.overlap_enclosure_indefinite pq whole k).right)
      (fun k => F.lower_le_upper_enclosure G pq whole whole
        (fun r hr => h r (inside_trans hr whole)) k k)
    have second := RatioInterval.Sequence.order_trans_of_convergent (nested F) cG (nested G) first
      (fun k => (G.overlap_enclosure_indefinite pq whole k).left)
    FiniteRatio.le_trans (part F).left (FiniteRatio.le_trans (second n) (part G).right)
  let M := Nat.max n m
  FiniteRatio.le_trans
    ((F.convergent_between oD cx cy).nested n M (Nat.le_max_left _ _)).left
    (FiniteRatio.le_trans (level M)
      ((G.convergent_between oD cx cy).nested m M (Nat.le_max_right _ _)).right)

end Omega.Integral.StreamExtension
