/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Data.FiniteRatio.Order

/-!
Omega original.

The order of exact finite ratios as a computed truth value.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteRatio

open Omega

/-- The comparison of two ratios as a truth value. -/
def ble (x y : FiniteRatio) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun _ => Bool.true) (fun _ => Bool.false) (y.sub x).num

/-- The comparison is `true` exactly when the first ratio is at most the second. -/
theorem ble_iff {x y : FiniteRatio} : Iff (Eq (ble x y) Bool.true) (Le x y) :=
  have order := zero_le_iff_num_nonneg.symm.trans (sub_nonneg_iff (a := x) (b := y))
  Int.rec (motive := fun t => Iff (Int.NonNeg t) (Le x y) →
      Iff (Eq (Int.rec (motive := fun _ => Bool) (fun _ => Bool.true) (fun _ => Bool.false) t)
        Bool.true) (Le x y))
    (fun n e => Iff.intro (fun _ => e.mp (Int.NonNeg.mk n)) (fun _ => rfl))
    (fun n e => Iff.intro (fun t => False.elim (Bool.ne_true_of_eq_false rfl t))
      (fun l => False.elim (Int.not_nonneg_negSucc n (e.mpr l)))) (y.sub x).num order

end Omega.FiniteRatio
