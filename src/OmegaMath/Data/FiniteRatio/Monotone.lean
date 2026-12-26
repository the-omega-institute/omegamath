/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Data.FiniteRatio.MinMax

/-!
Omega original.

The least and the greatest of two ordered ratios, and the strict reversal of the order of
positive ratios by the inverse.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteRatio

/-- The least of two ordered ratios is the first. -/
theorem min_of_le {x y : FiniteRatio} (h : Le x y) : Equivalent (min x y) x :=
  le_antisymm (min_le_left x y) (le_min (le_refl x) h)

/-- The greatest of two ordered ratios is the second. -/
theorem max_of_le {x y : FiniteRatio} (h : Le x y) : Equivalent (max x y) y :=
  le_antisymm (max_le h (le_refl y)) (le_max_right x y)

/-- The inverse strictly reverses the order of positive ratios. -/
theorem inv_lt_inv {a b : FiniteRatio} (ha : Lt zero a) (h : Lt a b) : Lt b.inv a.inv :=
  And.intro (inv_le_inv_of_pos ha h.left)
    (fun e => h.right (equivalent_symm (equivalent_trans (equivalent_symm (inv_inv b))
      (equivalent_trans (inv_congr e) (inv_inv a)))))

/-- The inverse of one is one. -/
theorem inv_one : Equivalent one.inv one :=
  equivalent_symm (equivalent_inv_of_mul_eq_one (one_mul one))

end Omega.FiniteRatio
