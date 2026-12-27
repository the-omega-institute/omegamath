/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Enclosure

/-!
Omega original.

The reciprocal as an interval extension on an interval of positive numbers. Its integral from `a`
to `b` is a computed stream of rational intervals although the integrand is not a polynomial.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open Omega.Polynomial (Expr Variables prove e0 e1 e2)
open FiniteRatio (Le Lt Equivalent zero)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Ordered AvoidsZero)

private theorem positive_ends {D I : RatioInterval} (hD : Lt zero D.lower) (o : Ordered I)
    (h : Inside I D) : And (Lt zero I.lower) (Lt zero I.upper) :=
  have low := FiniteRatio.lt_of_lt_of_le hD h.left
  And.intro low (FiniteRatio.lt_of_lt_of_le low o)

/-- For ordered intervals inside an interval with positive lower endpoint both endpoints are
positive. -/
theorem avoidsZero_of_inside {D I : RatioInterval} (hD : Lt zero D.lower) (o : Ordered I)
    (h : Inside I D) : AvoidsZero I := Or.inl (positive_ends hD o h)

/-- The inverted interval as a monotone interval map on an interval with positive lower
endpoint. -/
def reciprocalMap (D : RatioInterval) (hD : Lt zero D.lower) : IntervalMap D where
  toFun := RatioInterval.inv
  ordered _ o h := (RatioInterval.ordered_inv_iff (avoidsZero_of_inside hD o h)).mpr o
  inside _ _ o h g := (RatioInterval.inside_inv_iff
    (avoidsZero_of_inside hD o (RatioInterval.inside_trans h g))
    (avoidsZero_of_inside hD
      (FiniteRatio.le_trans h.left (FiniteRatio.le_trans o h.right)) g)).mpr h

/-- On intervals inside `D` with lower endpoint `d > 0`, the inverted interval is at most `1 / d²`
times as wide as the interval. -/
theorem width_inv_le_factor (D : RatioInterval) (hD : Lt zero D.lower) (I : RatioInterval)
    (o : Ordered I) (h : Inside I D) :
    Le I.inv.width ((D.lower.mul D.lower).inv.mul I.width) :=
  let s := D.lower.mul D.lower
  have hs : Lt zero s := FiniteRatio.mul_pos hD hD
  have far {x : FiniteRatio} (l : Le D.lower x) : Le D.lower x.abs :=
    FiniteRatio.le_trans l (FiniteRatio.le_abs_self x)
  have bound : Le (s.mul I.inv.width.abs) I.width :=
    FiniteRatio.le_congr (equivalent_refl _)
      (FiniteRatio.abs_of_nonneg (FiniteRatio.sub_nonneg_iff.mpr o))
      (RatioInterval.abs_width_inv_le hD (far h.left) (far (FiniteRatio.le_trans h.left o)))
  FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
    (FiniteRatio.le_of_mul_le_mul_left hs (FiniteRatio.le_congr (equivalent_refl _)
      (equivalent_symm (equivalent_trans (equivalent_symm (rationalRingLaws.mul_assoc s s.inv _))
        (equivalent_trans (FiniteRatio.mul_congr
            (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hs)) (equivalent_refl _))
          (FiniteRatio.one_mul I.width)))) bound))

/-- The reciprocal as an interval extension on an interval with positive lower endpoint. -/
def reciprocalExtension (D : RatioInterval) (hD : Lt zero D.lower) : Extension D :=
  Extension.ofFactor (reciprocalMap D hD) (D.lower.mul D.lower).inv
    (FiniteRatio.le_of_lt (FiniteRatio.inv_pos_iff.mpr (FiniteRatio.mul_pos hD hD)))
    (width_inv_le_factor D hD)

private theorem width_pieces_inv {a ℓ : FiniteRatio} (ha : Lt zero a) (hℓ : Le zero ℓ) (N : Nat) :
    Equivalent (pieces RatioInterval.inv a ℓ N).width (ℓ.mul (a.inv.sub (node a ℓ N).inv)) :=
  Nat.rec (motive := fun N => Equivalent (pieces RatioInterval.inv a ℓ N).width
      (ℓ.mul (a.inv.sub (node a ℓ N).inv)))
    (equivalent_trans (FiniteRatio.sub_self zero) (equivalent_symm (equivalent_trans
      (FiniteRatio.mul_congr (equivalent_refl ℓ) (equivalent_trans
        (FiniteRatio.add_congr (equivalent_refl _)
          (FiniteRatio.neg_congr (FiniteRatio.inv_congr (node_zero a ℓ))))
        (FiniteRatio.sub_self a.inv)))
      (FiniteRatio.mul_zero ℓ))))
    (fun N ih =>
      let I := cell a ℓ N
      have o : Ordered I := ordered_cell hℓ N
      have low : Lt zero I.lower := FiniteRatio.lt_of_lt_of_le ha
        (FiniteRatio.le_congr (node_zero a ℓ) (equivalent_refl _) (node_le hℓ (Nat.zero_le N)))
      have oi : Ordered I.inv := (RatioInterval.ordered_inv_iff
        (Or.inl (And.intro low (FiniteRatio.lt_of_lt_of_le low o)))).mpr o
      equivalent_trans (RatioInterval.width_add _ _)
        (equivalent_trans (FiniteRatio.add_congr ih (RatioInterval.width_point_mul hℓ oi))
          (equivalent_trans (equivalent_symm (rationalRingLaws.mul_add ℓ _ _))
            (FiniteRatio.mul_congr (equivalent_refl ℓ) (FiniteRatio.sub_add_sub_cancel
              a.inv (node a ℓ N).inv (node a ℓ N.succ).inv))))) N

/-- For rational `0 < a ≤ b` the enclosures of the integral of `1 / x` from `a` to `b` are nested,
and the one of level `n` has width exactly `(b - a)² / (a b 2 ^ n)`. -/
theorem reciprocal_enclosure {a b : FiniteRatio} (ha : Lt zero a) (hab : Le a b) :
    And (RatioInterval.Sequence.Nested (enclosure RatioInterval.inv a b))
      (∀ n, Equivalent (enclosure RatioInterval.inv a b n).width.abs
        (((a.mul b).inv.mul ((b.sub a).mul (b.sub a))).mul (FiniteRatio.dyadic n))) :=
  And.intro (nested_enclosure (reciprocalMap ⟨a, b⟩ ha) hab (RatioInterval.inside_refl _))
    (fun n =>
      let x := b.sub a
      let s := a.mul b
      let d := FiniteRatio.dyadic n
      have hb : Lt zero b := FiniteRatio.lt_of_lt_of_le ha hab
      have gap : Equivalent (a.inv.sub b.inv) (s.inv.mul x) :=
        equivalent_symm (equivalent_trans
          (FiniteRatio.mul_congr (equivalent_refl s.inv) (equivalent_symm
            (equivalent_trans (FiniteRatio.mul_comm s _)
              (RatioInterval.width_inv (I := ⟨a, b⟩) (FiniteRatio.ne_zero_of_pos ha)
                (FiniteRatio.ne_zero_of_pos hb)))))
          (FiniteRatio.inv_mul_cancel_left
            (FiniteRatio.ne_zero_of_pos (FiniteRatio.mul_pos ha hb)) _))
      equivalent_trans (FiniteRatio.abs_of_nonneg
          (FiniteRatio.sub_nonneg_iff.mpr (ordered_enclosure RatioInterval.inv a b n)))
        (equivalent_trans (width_pieces_inv ha (pieceLength_nonneg hab n) _)
          (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _) (equivalent_trans
              (FiniteRatio.add_congr (equivalent_refl _) (FiniteRatio.neg_congr
                (FiniteRatio.inv_congr (node_pieceLength a b n)))) gap))
            (prove rationalRing rationalRingLaws
              (.cons x (.cons d (.cons s.inv (Variables.nil rationalRing))))
              (.mul (.mul e0 e1) (.mul e2 e0)) (.mul (.mul e2 (.mul e0 e0)) e1) rfl))))

/-- For rational `0 < a ≤ b` the integral of `1 / x` from `a` to `b` is an ordered nested sequence
of rational intervals of width at most `2 ^ -k`. -/
theorem isDyadic_reciprocal {a b : FiniteRatio} (ha : Lt zero a) (hab : Le a b) :
    RatioInterval.Sequence.IsDyadic (integral (reciprocalExtension ⟨a, b⟩ ha) a b) :=
  isDyadic_integral _ hab (RatioInterval.inside_refl _)

end Omega.Integral
