/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Corner

/-!
Omega original.

Intervals of exact ratios widened on both sides. Widening two factors by a small amount moves the
endpoints of their product outwards by at most a small amount, so a strict bound of a product still
holds for some widened factors.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open FiniteRatio (Le Lt Equivalent zero one min max abs)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)

/-- The interval widened by `ε`: the lower endpoint is lowered by `ε` and the upper one raised by
`ε`. For nonnegative `ε` this enlarges an ordered interval, but a reversed one can lose points. -/
def widen (I : RatioInterval) (ε : FiniteRatio) : RatioInterval :=
  ⟨I.lower.sub ε, I.upper.add ε⟩

/-- For every positive `g` there is a positive `ε` such that the product of the factors widened by
`ε` reaches less than `g` beyond each endpoint of their product. The endpoints of the factors need
not be in order. -/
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
          (FiniteRatio.le_trans (FiniteRatio.add_le_add_right (mul_between hp hq).left z.neg)
            (FiniteRatio.le_trans (FiniteRatio.le_abs_self ((p.mul q).sub z))
              (FiniteRatio.le_of_equivalent (FiniteRatio.abs_sub_comm (p.mul q) z)))))))
      (FiniteRatio.lt_iff_not_le.mpr (fun k => FiniteRatio.lt_iff_not_le.mp d
        (FiniteRatio.le_trans (FiniteRatio.le_sub_iff_add_le.mpr k)
          (FiniteRatio.le_trans
            (FiniteRatio.add_le_add_left (FiniteRatio.neg_le_neg (mul_between hp hq).right) z)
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
      (mul_lower_elim (I := widen I ε) (J := widen J ε) above ll.left lu.left ul.left uu.left)
      (mul_upper_elim (I := widen I ε) (J := widen J ε) below
        ll.right lu.right ul.right uu.right))))

/-- A strict lower bound of a product is a strict lower bound of the product of the factors widened
by some positive `ε`. -/
theorem mul_lower_margin (I J : RatioInterval) {x : FiniteRatio} (h : Lt x (mul I J).lower) :
    Exists (fun ε => And (Lt zero ε) (Lt x (mul (widen I ε) (widen J ε)).lower)) :=
  (widen_mul I J (FiniteRatio.sub_pos_iff.mpr h)).elim (fun ε w =>
    Exists.intro ε (And.intro w.left (FiniteRatio.lt_congr
      (FiniteRatio.sub_sub_self (mul I J).lower x) (equivalent_refl _) w.right.left)))

/-- A strict upper bound of a product is a strict upper bound of the product of the factors widened
by some positive `ε`. -/
theorem mul_upper_margin (I J : RatioInterval) {x : FiniteRatio} (h : Lt (mul I J).upper x) :
    Exists (fun ε => And (Lt zero ε) (Lt (mul (widen I ε) (widen J ε)).upper x)) :=
  (widen_mul I J (FiniteRatio.sub_pos_iff.mpr h)).elim (fun ε w =>
    Exists.intro ε (And.intro w.left (FiniteRatio.lt_congr
      (equivalent_refl _) (equivalent_trans (rationalRingLaws.add_comm _ _)
        (FiniteRatio.sub_add_cancel x (mul I J).upper)) w.right.right)))

end Omega.RatioInterval
