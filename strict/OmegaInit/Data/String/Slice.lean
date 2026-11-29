/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving, Markus Himmel
-/
module
prelude
public import OmegaInit.Data.String.Basic
public import OmegaInit.Data.String.Pattern

noncomputable section

public section

namespace Omega

inductive String.Slice.SplitIterator.PlausibleStep : Type

end Omega

end
end

port_definition String.Slice.instHAppend with_native_code keeping_private_names with_pinned_visibility
port_private_declaration String.Slice.intercalate.go.match_1 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.intercalate.go._f by_constructive_rules keeping_private_names
port_structural_code private String.Slice.intercalate.go on_arg 3 keeping_private_names
port_private_declaration String.Slice.intercalate.match_1 by_constructive_rules keeping_private_names
port_definition String.Slice.intercalate with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.join with_native_code keeping_private_names with_pinned_visibility

port_definition String.Slice.skipPrefix? with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.Pos.skip? with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.skipSuffix? with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.Pos.revSkip? with_native_code keeping_private_names with_pinned_visibility

port_definition String.Slice.back? with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.back with_native_code keeping_private_names with_pinned_visibility
port_private_declaration String.Slice.beq._proof_1 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.beq._proof_2 using fun s₁ _ h =>
  Omega.Nat.le_of_eq ((Omega.congrArg (fun q : Omega.String.Pos.Raw => q.byteIdx)
    (Omega.String.Pos.Raw.offsetBy_zero (p := s₁.rawEndPos))).trans h)
port_definition String.Slice.beq with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.instBEq with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.String.Slice.instBEq
port_definition String.Slice.front? with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.front with_native_code keeping_private_names with_pinned_visibility

port_definition String.Slice.hash with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.instHashable with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.String.Slice.instHashable
