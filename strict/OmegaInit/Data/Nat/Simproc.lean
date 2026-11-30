/-
Copyright (c) 2023 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Hendrix
-/
module
prelude
public import OmegaInit.Core
import OmegaInit.Data.Bool
import OmegaInit.Data.Nat.Lemmas

port_proof Nat.Simproc.sub_add_eq_comm by_constructive_casts
port_proof Nat.Simproc.add_sub_add_le by_constructive_casts
port_proof Nat.Simproc.add_sub_add_ge by_constructive_casts
port_proof Nat.Simproc.add_sub_le by_constructive_casts
port_proof Nat.Simproc.beqEqOfEqEq by_constructive_casts
port_proof Nat.Simproc.beqFalseOfEqFalse by_constructive_casts
port_proof Nat.Simproc.bneEqOfEqEq by_constructive_casts
port_proof Nat.Simproc.bneTrueOfEqFalse by_constructive_casts

/- The following pinned offset rewrites require equality of the propositions.
NatSimproc proves equality of their Boolean decisions at every input satisfying
the original bound, including the false or true result for one-sided offsets.

Nat.Simproc.add_eq_add_le, Nat.Simproc.add_eq_add_ge, Nat.Simproc.add_eq_le,
Nat.Simproc.eq_add_le, Nat.Simproc.add_eq_gt, Nat.Simproc.eq_add_gt.
Nat.Simproc.add_le_add_le, Nat.Simproc.add_le_add_ge, Nat.Simproc.add_le_le,
Nat.Simproc.le_add_ge, Nat.Simproc.add_le_gt, Nat.Simproc.le_add_le.

The original proposition equalities remain open. -/
