/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Robert Y. Lewis, Keeley Hoek, Mario Carneiro
-/
module
prelude
public import OmegaInit.Data.Order.Classes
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


namespace Omega.Fin

public theorem zero_le [NeZero n] (a : Fin n) : Nat.le Nat.zero a.val := Nat.zero_le _

attribute [local instance] Omega.instLEFin Omega.instLTFin

public instance instIsLinearOrder {n : Nat} : @Std.IsLinearOrder (Fin n) (@instLEFin n) where
  le_refl a := Nat.le_refl a.val
  le_trans _ _ _ := Nat.le_trans
  le_antisymm _ _ h k := Fin.ext (Nat.le_antisymm h k)
  le_total a b := Nat.le_total a.val b.val

public instance instLawfulOrderLT {n : Nat} : @Std.LawfulOrderLT (Fin n) (@instLTFin n) (@instLEFin n) where
  lt_iff _ _ := Iff.intro (fun h => And.intro (Nat.le_of_lt h) (Nat.not_le_of_lt h))
    (fun h => Nat.lt_of_not_ge h.right)

end Omega.Fin

port_proof Fin.le_def by_constructive_rules
port_proof Fin.lt_def by_constructive_rules

attribute [instance] Omega.Fin.instNatPow

port_proof Fin.is_lt by_constructive_casts

port_proof Fin.is_le' by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Fin.val_add by_reflexivity with_pinned_visibility
port_proof Fin.val_mul by_reflexivity with_pinned_visibility
port_proof Fin.val_sub by_reflexivity with_pinned_visibility
port_proof Fin.val_mod by_reflexivity with_pinned_visibility
port_proof Fin.val_succ by_reflexivity with_pinned_visibility
port_proof Fin.div_val by_reflexivity with_pinned_visibility

port_private_declaration Fin.mul_assoc._simp_1_1 by_constructive_rules keeping_private_names
port_proof Fin.mul_assoc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.mul_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.mul_comm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.ofNat_add by_constructive_rules keeping_private_names with_pinned_visibility

attribute [defeq] Omega.Fin.mul_def
attribute [defeq] Omega.Fin.val_add
attribute [defeq] Omega.Fin.val_succ
attribute [defeq] Omega.Fin.natAdd_cast
attribute [defeq] Omega.Fin.val_mod
attribute [defeq] Omega.Fin.coe_natAdd
attribute [defeq] Omega.Fin.val_mul
attribute [defeq] Omega.Fin.div_val
attribute [defeq] Omega.Fin.natAdd_last
attribute [defeq] Omega.Fin.val_cast
attribute [defeq] Omega.Fin.natAdd_mk
attribute [defeq] Omega.Fin.val_natAdd
attribute [defeq] Omega.Fin.val_sub
attribute [defeq] Omega.Fin.castSucc_natAdd

port_proof Fin.le_antisymm_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.le_antisymm by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Fin.ne_of_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.le_of_lt by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Fin.cast_refl by_reflexivity with_pinned_visibility

port_proof Fin.val_eq_zero by_constructive_rules keeping_private_names with_pinned_visibility
