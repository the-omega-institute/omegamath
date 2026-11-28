/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
module
prelude
public import OmegaInit.Data.Fin.Basic
import OmegaInit.Data.Nat.MinMax

namespace Omega.Fin

public theorem instMin._proof_2 {n : Nat} (a b : Fin n) : Nat.lt (Nat.min a.val b.val) n :=
  Nat.lt_of_le_of_lt (Nat.min_le_left a.val b.val) a.isLt

public theorem instMax._proof_2 {n : Nat} (a b : Fin n) : Nat.lt (Nat.max a.val b.val) n :=
  Nat.max_lt.mpr (And.intro a.isLt b.isLt)

end Omega.Fin

port_definition Fin.instMin with_native_code
port_definition Fin.instMax with_native_code
attribute [instance] Omega.Fin.instMin Omega.Fin.instMax
port_proof Fin.val_min by_reflexivity
port_proof Fin.val_max by_reflexivity
