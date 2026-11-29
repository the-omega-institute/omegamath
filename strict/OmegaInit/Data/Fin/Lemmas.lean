/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Robert Y. Lewis, Keeley Hoek, Mario Carneiro
-/
module
prelude
public import OmegaInit.Data.Fin.Basic
public import OmegaInit.Data.Nat.PowMod
public import OmegaInit.Data.Int.Basic
import OmegaInit.Data.Int.Order

port_proof Fin.ext
port_proof Fin.val_cast by_reflexivity
port_proof Fin.val_natAdd by_reflexivity
port_proof Fin.coe_natAdd by_reflexivity
port_proof Fin.natAdd_mk by_reflexivity
port_proof Fin.natAdd_cast by_reflexivity
private theorem castZero {n n' : Nat} (i : Omega.Fin n) (h : Omega.Eq (Nat.add 0 n) n') :
    Omega.Eq (Omega.Fin.cast h (Omega.Fin.natAdd 0 i))
      (Omega.Fin.cast ((Omega.Nat.zero_add n).symm.trans h) i) :=
  Omega.Fin.eq_of_val_eq (Omega.Nat.zero_add i.val)

port_proof Fin.cast_natAdd_zero using castZero

/- Fin.natAdd_zero compares two functions. Their value projections reduce to
`fun i : Fin n => 0 + i.val` and `fun i => i.val`. Zero addition proves agreement
at each input. The original function equality is equivalent to equality of these
two projections for every bound. See OmegaChecks.InitInventory.FinAddition.
Specializing the definition of natAdd at zero would change the public reduction
of val_natAdd at a variable offset. -/

port_proof Fin.natAdd_last by_reflexivity
port_proof Fin.castSucc_natAdd by_reflexivity

port_proof Fin.ext_iff by_constructive_rules
port_proof Fin.mk.inj_iff by_constructive_rules
port_proof Fin.mk_eq_zero by_constructive_rules
port_proof Fin.zero_eq_mk by_constructive_rules
port_definition Fin.NatCast.instNatCast with_native_code with_pinned_visibility
port_definition Fin.intCast with_native_code with_pinned_visibility
port_definition Fin.IntCast.instIntCast with_native_code with_pinned_visibility
port_proof Fin.npow._proof_1 by_constructive_rules
port_definition Fin.npow with_native_code with_pinned_visibility
port_definition Fin.instNatPow with_native_code with_pinned_visibility

port_proof Fin.val_pow by_constructive_rules
port_proof Fin.pow_zero by_constructive_rules
port_proof Fin.pow_succ by_constructive_rules
port_proof Fin.ofNat.congr_simp by_constructive_rules

namespace Omega.Fin.NatCast
attribute [scoped instance] instNatCast
end Omega.Fin.NatCast

namespace Omega.Fin.IntCast
attribute [scoped instance] instIntCast
end Omega.Fin.IntCast

attribute [instance] Omega.Fin.instNatPow

port_proof Fin.is_lt by_constructive_casts

port_proof Fin.is_le' by_constructive_rules keeping_private_names with_pinned_visibility
