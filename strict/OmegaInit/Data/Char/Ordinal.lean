/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Markus Himmel
-/
module
prelude
public import OmegaInit.Data.Fin.OverflowAware
public import OmegaInit.Data.Function
public import OmegaInit.Data.Char.Basic
import OmegaInit.Data.UInt.Lemmas
import OmegaInit.Data.Fin.Lemmas
import OmegaInit.Data.Order.Lemmas
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.Option.Lemmas
import OmegaInit.Omega.LinearCombo
import OmegaInit.Omega.Int
import OmegaInit.Omega.Constraint
import OmegaInit.Data.Int.OfNat
import OmegaInit.Data.Int.Lemmas
import OmegaInit.Data.Int.Order
import OmegaInit.Data.List.Basic

port_definition Char.numSurrogates with_native_code with_pinned_visibility
port_definition Char.numCodePoints with_native_code with_pinned_visibility
port_private_declaration Char.ordinal._proof_1 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.ordinal._proof_2 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_definition Char.ordinal with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Char.ofOrdinal._proof_1 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.ofOrdinal._proof_2 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.ofOrdinal._proof_3 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.ofOrdinal._proof_4 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_definition Char.ofOrdinal with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Char.succ?._proof_1 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.succ?._proof_2 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.succ?._proof_3 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.succ?._proof_5 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_definition Char.succ? with_native_code keeping_private_names with_pinned_visibility
port_definition Char.succMany? with_native_code with_pinned_visibility
port_alternative_proof Char.coe_ordinal from OmegaChecks.InitPort.Alternatives.Range.Characters by_constructive_rules keeping_private_names
port_proof Char.ordinal_zero by_reflexivity
port_proof Char.val_ofOrdinal._proof_1 using Omega.Char.ofOrdinal._proof_1
port_proof Char.val_ofOrdinal._proof_2 using Omega.Char.ofOrdinal._proof_3
port_alternative_proof Char.val_ofOrdinal from OmegaChecks.InitPort.Alternatives.Range.Characters by_constructive_rules keeping_private_names
port_alternative_proof Char.ofOrdinal_ordinal from OmegaChecks.InitPort.Alternatives.Range.Characters by_constructive_rules keeping_private_names
port_alternative_proof Char.ordinal_ofOrdinal from OmegaChecks.InitPort.Alternatives.Range.Characters by_constructive_rules keeping_private_names
port_proof Char.ordinal_inj by_constructive_rules
port_proof Char.ordinal_injective by_constructive_rules
port_proof Char.ofOrdinal_inj by_constructive_rules
port_proof Char.ofOrdinal_injective by_constructive_rules
port_alternative_proof Char.ordinal_le_of_le from OmegaChecks.InitPort.Alternatives.Range.Characters by_constructive_rules keeping_private_names
port_alternative_proof Char.ofOrdinal_le_of_le from OmegaChecks.InitPort.Alternatives.Range.Characters by_constructive_rules keeping_private_names
port_proof Char.le_iff_ordinal_le by_constructive_rules
port_proof Char.le_iff_ofOrdinal_le by_constructive_rules
namespace Omega.Char
private theorem lessOfReversedOrder {a b c d : Nat} (rev : Iff (Nat.le b a) (Nat.le d c)) :
    Iff (Nat.lt a b) (Nat.lt c d) :=
  Iff.intro (fun h => Nat.lt_of_not_le (fun ge => Nat.not_le_of_lt h (rev.mpr ge)))
    (fun h => Nat.lt_of_not_le (fun ge => Nat.not_le_of_lt h (rev.mp ge)))

private theorem ordinalStrict {c d : Char} :
    Iff (LT.lt c d) (Nat.lt c.ordinal.val d.ordinal.val) :=
  lessOfReversedOrder (le_iff_ordinal_le (c := d) (d := c))

private theorem ofOrdinalStrict {f g : Fin Char.numCodePoints} :
    Iff (Nat.lt f.val g.val) (LT.lt (Char.ofOrdinal f) (Char.ofOrdinal g)) :=
  lessOfReversedOrder (le_iff_ofOrdinal_le (f := g) (g := f))
end Omega.Char

port_proof Char.lt_iff_ordinal_lt using Omega.Char.ordinalStrict
port_proof Char.lt_iff_ofOrdinal_lt using Omega.Char.ofOrdinalStrict
port_alternative_proof Char.succ?_eq from OmegaChecks.InitPort.Alternatives.Range.Characters by_constructive_rules keeping_private_names
port_alternative_proof Char.map_ordinal_succ? from OmegaChecks.InitPort.Alternatives.Range.Characters by_constructive_rules keeping_private_names
port_proof Char.succMany?_eq by_constructive_rules

attribute [simp] Omega.Char.ordinal_zero Omega.Char.ofOrdinal_ordinal Omega.Char.ordinal_ofOrdinal
port_grind_pattern Char.coe_ordinal
port_grind_pattern Char.val_ofOrdinal

port_private_declaration Char.coe_ordinal._proof_1_2 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.ofOrdinal.eq_1 by_reflexivity exposing_proof
port_private_declaration Char.ofOrdinal_le_of_le._proof_1_4 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.ofOrdinal_le_of_le._proof_1_5 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.ofOrdinal_le_of_le._proof_1_6 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.ofOrdinal_le_of_le._simp_1_1 by_reflexivity
port_private_declaration Char.ofOrdinal_le_of_le._simp_1_2 by_reflexivity
port_private_declaration Char.ofOrdinal_le_of_le._simp_1_3 by_reflexivity
port_private_declaration Char.ofOrdinal_ordinal._proof_1_1 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.ofOrdinal_ordinal._proof_1_2 by_constructive_rules
port_private_declaration Char.ofOrdinal_ordinal._proof_1_3 by_constructive_rules
port_private_declaration Char.ofOrdinal_ordinal._proof_1_4 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.ofOrdinal_ordinal._proof_1_5 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.ofOrdinal_ordinal._proof_1_6 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.ordinal.eq_1 by_reflexivity exposing_proof
port_private_declaration Char.ordinal_le_of_le._proof_1_4 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.ordinal_le_of_le._simp_1_1 by_reflexivity
port_private_declaration Char.ordinal_le_of_le._simp_1_2 by_reflexivity
port_private_declaration Char.ordinal_le_of_le._simp_1_3 by_reflexivity
port_private_declaration Char.ordinal_ofOrdinal._proof_1_1 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.ordinal_ofOrdinal._proof_1_2 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.succ?._simp_2 by_reflexivity
port_private_declaration Char.succ?.eq_def by_reflexivity exposing_proof
port_proof Char.succ?.fun_cases_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Char.succ?_eq._proof_1_10 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.succ?_eq._proof_1_11 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.succ?_eq._proof_1_12 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.succ?_eq._proof_1_13 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.succ?_eq._proof_1_5 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.succ?_eq._proof_1_6 by_constructive_rules
port_private_declaration Char.succ?_eq._proof_1_7 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.succ?_eq._proof_1_8 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.succ?_eq._proof_1_9 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.val_ofOrdinal._proof_1_2 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.val_ofOrdinal._proof_1_3 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.val_ofOrdinal._proof_1_4 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.val_ofOrdinal._proof_1_5 from OmegaChecks.InitPort.Alternatives.Range.Characters
port_private_declaration Char.val_ofOrdinal._proof_1_6 from OmegaChecks.InitPort.Alternatives.Range.Characters

/- Char.ordinal_comp_ofOrdinal and Char.ofOrdinal_comp_ordinal equate whole functions.
The round trips at each ordinal and character are ordinal_ofOrdinal and ofOrdinal_ordinal.
The pinned proofs apply function extensionality to these pointwise equalities. -/

/- The following pinned simp proofs use propositional extensionality to turn an
iff into an equality of propositions. The strict equalities remain open.
* Char.lt_iff_ofOrdinal_lt._simp_1_1 and Char.lt_iff_ordinal_lt._simp_1_1
  identify strict order with weak order and failure of the reverse inequality.
* Char.lt_iff_ofOrdinal_lt._simp_1_2 and Char.lt_iff_ordinal_lt._simp_1_2
  identify weak order with weak order after converting both operands.
* Char.ofOrdinal_inj._simp_1 and Char.ordinal_inj._simp_1 identify equality
  of converted operands with equality of the original operands.
* Char.succ?._simp_3 identifies `¬ a < b` with `b ≤ a` for natural numbers.
* Char.succ?._simp_4 identifies UInt32 equality with equality of natural values.
* Char.succ?_eq._simp_1_2 identifies character equality with UInt32 value equality.
* Char.succ?_eq._simp_1_3 identifies `x = if p then x else y` with `¬p → x = y`.
* Char.succ?_eq._simp_1_4 identifies `a = a + b` with `b = 0` for UInt32. -/
