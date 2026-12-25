/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Product

/-!
Omega original.

The product of two intervals of exact ratios consists exactly of the products of their points.
Only the reciprocals of exact ratios are used, so no completeness is involved.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open FiniteRatio (Le Lt Equivalent zero one min max abs)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)

/-- Multiplying by a fixed ratio carries the points of an interval to points between the
multiplied endpoints. -/
theorem mem_scale (e : FiniteRatio) {y : FiniteRatio} {J : RatioInterval} (h : Mem y J) :
    Mem (e.mul y) ⟨e.mul J.lower, e.mul J.upper⟩ :=
  mem_iff.mpr (Or.elim (FiniteRatio.le_total zero e)
    (fun s => Or.elim (mem_iff.mp h)
      (fun g => Or.inl (And.intro (FiniteRatio.mul_le_mul_of_nonneg_left s g.left)
        (FiniteRatio.mul_le_mul_of_nonneg_left s g.right)))
      (fun g => Or.inr (And.intro (FiniteRatio.mul_le_mul_of_nonneg_left s g.left)
        (FiniteRatio.mul_le_mul_of_nonneg_left s g.right))))
    (fun s => Or.elim (mem_iff.mp h)
      (fun g => Or.inr (And.intro (FiniteRatio.mul_le_mul_of_nonpos_left s g.right)
        (FiniteRatio.mul_le_mul_of_nonpos_left s g.left)))
      (fun g => Or.inl (And.intro (FiniteRatio.mul_le_mul_of_nonpos_left s g.right)
        (FiniteRatio.mul_le_mul_of_nonpos_left s g.left)))))

/-- Every ratio between two multiples of the endpoints of an interval by a fixed ratio is the
multiple of a point of the interval by that ratio. -/
theorem exists_mul_of_mem_scale {e z : FiniteRatio} {J : RatioInterval}
    (h : Mem z ⟨e.mul J.lower, e.mul J.upper⟩) :
    Exists (fun y => And (Mem y J) (Equivalent z (e.mul y))) :=
  Or.elim (FiniteRatio.equivalent_or_not e zero)
    (fun e0 =>
      have vanish (y : FiniteRatio) : Equivalent (e.mul y) zero :=
        FiniteRatio.mul_eq_zero_iff.mpr (Or.inl e0)
      have z0 : Equivalent z zero :=
        mem_point_iff.mp (mem_of_same (J := point zero) (And.intro (vanish _) (vanish _)) h)
      Exists.intro J.lower
        (And.intro (mem_lower J) (equivalent_trans z0 (equivalent_symm (vanish _)))))
    (fun ne => Exists.intro (e.inv.mul z) (And.intro
      (mem_of_same (And.intro (FiniteRatio.inv_mul_cancel_left ne J.lower)
        (FiniteRatio.inv_mul_cancel_left ne J.upper)) (mem_scale e.inv h))
      (equivalent_symm (equivalent_trans
        (FiniteRatio.mul_congr (equivalent_symm (FiniteRatio.inv_inv e)) (equivalent_refl _))
        (FiniteRatio.inv_mul_cancel_left
          (fun g => ne (FiniteRatio.inv_eq_zero_iff.mp g)) z)))))

/-- `z` is the product of a point of `I` and a point of `J`. -/
private def IsProduct (I J : RatioInterval) (z : FiniteRatio) : Prop :=
  Exists (fun x => Exists (fun y => And (Mem x I) (And (Mem y J) (Equivalent z (x.mul y)))))

private theorem product_fixed_left {I J : RatioInterval} {x z : FiniteRatio} (hx : Mem x I)
    (h : Mem z ⟨x.mul J.lower, x.mul J.upper⟩) : IsProduct I J z :=
  Exists.elim (exists_mul_of_mem_scale h) (fun y g => Exists.intro x (Exists.intro y
    (And.intro hx g)))

private theorem product_fixed_right {I J : RatioInterval} {y z : FiniteRatio} (hy : Mem y J)
    (h : Mem z ⟨I.lower.mul y, I.upper.mul y⟩) : IsProduct I J z :=
  have h' : Mem z ⟨y.mul I.lower, y.mul I.upper⟩ :=
    mem_of_same (And.intro (FiniteRatio.mul_comm _ _) (FiniteRatio.mul_comm _ _)) h
  Exists.elim (exists_mul_of_mem_scale h') (fun x g => Exists.intro x (Exists.intro y
    (And.intro g.left (And.intro hy
      (equivalent_trans g.right (FiniteRatio.mul_comm y x))))))

/-- One step along an edge from `p` to `q`: `z` lies on the edge, or `q` is still below `z`. -/
private theorem step {p q z : FiniteRatio} {R : Prop} (edge : Mem z ⟨p, q⟩ → R)
    (next : Le q z → R) (h : Le p z) : R :=
  Or.elim (FiniteRatio.le_total q z) next
    (fun g => edge (mem_iff.mpr (Or.inl (And.intro h g))))

private theorem step_back {p q z : FiniteRatio} {R : Prop} (edge : Mem z ⟨p, q⟩ → R)
    (next : Le p z → R) (h : Le q z) : R :=
  Or.elim (FiniteRatio.le_total p z) next
    (fun g => edge (mem_iff.mpr (Or.inr (And.intro h g))))

private theorem product_of_between {I J : RatioInterval} {z : FiniteRatio}
    (hl : Le (mul I J).lower z) (hu : Le z (mul I J).upper) : IsProduct I J z :=
  have lowerI := product_fixed_left (J := J) (z := z) (mem_lower I)
  have upperI := product_fixed_left (J := J) (z := z) (mem_upper I)
  have lowerJ := product_fixed_right (I := I) (z := z) (mem_lower J)
  have upperJ := product_fixed_right (I := I) (z := z) (mem_upper J)
  have corner {x y : FiniteRatio} (hx : Mem x I) (hy : Mem y J) (below : Le (x.mul y) z)
      (above : Le z (x.mul y)) : IsProduct I J z :=
    Exists.intro x (Exists.intro y
      (And.intro hx (And.intro hy (FiniteRatio.le_antisymm above below))))
  have start : Le (I.lower.mul J.lower) z → IsProduct I J z := fun ll =>
    step lowerI (fun lu => step lowerJ (fun ul => step upperI (fun uu =>
      mul_upper_elim (I := I) (J := J) (fun q => Le z q → IsProduct I J z)
        (corner (mem_lower I) (mem_lower J) ll) (corner (mem_lower I) (mem_upper J) lu)
        (corner (mem_upper I) (mem_lower J) ul) (corner (mem_upper I) (mem_upper J) uu)
        hu) ul) ll) ll
  mul_lower_elim (I := I) (J := J) (fun q => Le q z → IsProduct I J z)
    start (step_back lowerI start) (step_back lowerJ start)
    (step_back upperJ (step_back lowerI start)) hl

/-- A ratio lies between the endpoints of the product interval exactly when it is a product of a
point of the first interval and a point of the second. The endpoints need not be in order. -/
theorem mul_range (I J : RatioInterval) (z : FiniteRatio) :
    Iff (And (Le (mul I J).lower z) (Le z (mul I J).upper))
      (Exists (fun x => Exists (fun y =>
        And (Mem x I) (And (Mem y J) (Equivalent z (x.mul y)))))) :=
  Iff.intro (fun h => product_of_between h.left h.right)
    (fun h => Exists.elim h (fun _ hx => Exists.elim hx (fun _ g =>
      have m := mul_between g.left g.right.left
      have e := equivalent_symm g.right.right
      And.intro (FiniteRatio.le_congr (equivalent_refl _) e m.left)
        (FiniteRatio.le_congr e (equivalent_refl _) m.right))))

end Omega.RatioInterval
