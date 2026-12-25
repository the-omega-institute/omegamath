/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Corner

/-!
Omega original.

Enlarged intervals of exact ratios. A small enlargement of two factors moves the endpoints of
their product by little, so a strict bound of a product still holds for some enlarged factors.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open FiniteRatio (Le Lt Equivalent zero one min max abs)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)

/-- The interval enlarged by `ε` on both sides. -/
def widen (I : RatioInterval) (ε : FiniteRatio) : RatioInterval :=
  ⟨I.lower.sub ε, I.upper.add ε⟩

/-- For every positive `g`, some positive enlargement of both factors extends their product by less
than `g` on each side. The endpoints need not be in order. -/
theorem widen_mul (I J : RatioInterval) {g : FiniteRatio} (hg : Lt zero g) :
    Exists (fun ε => And (Lt zero ε)
      (And (Lt ((mul I J).lower.sub g) (mul (widen I ε) (widen J ε)).lower)
        (Lt (mul (widen I ε) (widen J ε)).upper ((mul I J).upper.add g)))) :=
  let above := fun z => Lt ((mul I J).lower.sub g) z
  let below := fun z => Lt z ((mul I J).upper.add g)
  have near : ∀ {p q z}, Mem p I → Mem q J → Lt (z.sub (p.mul q)).abs g →
      And (above z) (below z) := fun {p q z} hp hq d =>
    And.intro
      (FiniteRatio.lt_iff_not_le.mpr (fun k => FiniteRatio.lt_iff_not_le.mp d
        (FiniteRatio.le_trans
          (FiniteRatio.le_sub_iff_add_le.mpr (FiniteRatio.le_congr
            (rationalRingLaws.add_comm g z) (equivalent_refl _)
            (FiniteRatio.le_sub_iff_add_le.mp k)))
          (FiniteRatio.le_trans (FiniteRatio.add_le_add_right (mul_mem hp hq).left z.neg)
            (FiniteRatio.le_trans (FiniteRatio.le_abs_self ((p.mul q).sub z))
              (FiniteRatio.le_of_equivalent (FiniteRatio.abs_sub_comm (p.mul q) z)))))))
      (FiniteRatio.lt_iff_not_le.mpr (fun k => FiniteRatio.lt_iff_not_le.mp d
        (FiniteRatio.le_trans (FiniteRatio.le_sub_iff_add_le.mpr k)
          (FiniteRatio.le_trans
            (FiniteRatio.add_le_add_left (FiniteRatio.neg_le_neg (mul_mem hp hq).right) z)
            (FiniteRatio.le_abs_self (z.sub (p.mul q)))))))
  have low (K : RatioInterval) : Le K.lower.abs K.magnitude := FiniteRatio.le_max_left _ _
  have high (K : RatioInterval) : Le K.upper.abs K.magnitude := FiniteRatio.le_max_right _ _
  (FiniteRatio.mul_uniform I.magnitude J.magnitude hg).elim (fun ε h =>
    have size : Equivalent ε.abs ε := FiniteRatio.abs_of_nonneg h.left.left
    have down (a : FiniteRatio) : Le ((a.sub ε).sub a).abs ε :=
      FiniteRatio.le_of_equivalent (equivalent_trans
        (FiniteRatio.abs_congr (FiniteRatio.add_sub_cancel_left a ε.neg))
        (equivalent_trans (FiniteRatio.abs_neg ε) size))
    have up (b : FiniteRatio) : Le ((b.add ε).sub b).abs ε :=
      FiniteRatio.le_of_equivalent (equivalent_trans
        (FiniteRatio.abs_congr (FiniteRatio.add_sub_cancel_left b ε)) size)
    have ll := near (mem_lower I) (mem_lower J) (h.right _ _ _ _ (low I) (low J) (down _) (down _))
    have lu := near (mem_lower I) (mem_upper J) (h.right _ _ _ _ (low I) (high J) (down _) (up _))
    have ul := near (mem_upper I) (mem_lower J) (h.right _ _ _ _ (high I) (low J) (up _) (down _))
    have uu := near (mem_upper I) (mem_upper J) (h.right _ _ _ _ (high I) (high J) (up _) (up _))
    Exists.intro ε (And.intro h.left (And.intro
      (lower_elim (I := widen I ε) (J := widen J ε) above ll.left lu.left ul.left uu.left)
      (upper_elim (I := widen I ε) (J := widen J ε) below
        ll.right lu.right ul.right uu.right))))

/-- A strict lower bound of a product is a strict lower bound of the product of some positive
enlargements of the factors. -/
theorem lower_margin (I J : RatioInterval) {x : FiniteRatio} (h : Lt x (mul I J).lower) :
    Exists (fun ε => And (Lt zero ε) (Lt x (mul (widen I ε) (widen J ε)).lower)) :=
  (widen_mul I J (FiniteRatio.sub_pos_iff.mpr h)).elim (fun ε w =>
    Exists.intro ε (And.intro w.left (FiniteRatio.lt_congr
      (FiniteRatio.sub_sub_self (mul I J).lower x) (equivalent_refl _) w.right.left)))

/-- A strict upper bound of a product is a strict upper bound of the product of some positive
enlargements of the factors. -/
theorem upper_margin (I J : RatioInterval) {x : FiniteRatio} (h : Lt (mul I J).upper x) :
    Exists (fun ε => And (Lt zero ε) (Lt (mul (widen I ε) (widen J ε)).upper x)) :=
  (widen_mul I J (FiniteRatio.sub_pos_iff.mpr h)).elim (fun ε w =>
    Exists.intro ε (And.intro w.left (FiniteRatio.lt_congr
      (equivalent_refl _) (FiniteRatio.add_sub_cancel (mul I J).upper x) w.right.right)))

end Omega.RatioInterval
