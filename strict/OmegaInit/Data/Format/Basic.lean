/-
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.String.Bootstrap
public import OmegaInit.Data.Int.Basic
import all OmegaInit.Data.Nat.Bitwise.Basic
import all OmegaInit.Data.Nat.Div.Basic
import all OmegaInit.Prelude
import OmegaInit.Control.State

noncomputable section

public section

namespace Omega

inductive Std.Format.FlattenBehavior where
  | allOrNone
  | fill

end Omega

port_inductive Std.Format

port_definition Std.Format.instBEqFlattenBehavior.beq with_native_code keeping_private_names with_pinned_visibility
port_definition Std.Format.instBEqFlattenBehavior with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.Std.Format.instBEqFlattenBehavior

port_definition Std.instInhabitedFormat.default with_native_code keeping_private_names with_pinned_visibility
port_definition Std.instInhabitedFormat with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.Std.instInhabitedFormat
port_definition Std.Format.instAppend with_native_code
attribute [instance] Omega.Std.Format.instAppend
port_definition Std.Format.bracket with_native_code
port_definition Std.Format.paren with_native_code

port_definition Std.Format.fill with_native_code with_pinned_visibility
port_definition Std.Format.bracketFill with_native_code with_pinned_visibility

port_native_records Std.ToFormat
namespace Omega.Std
export ToFormat (format)
end Omega.Std

port_private_declaration Std.Format.joinSep._sparseCasesOn_1 keeping_private_names
port_private_declaration Std.Format.joinSep.match_1 keeping_private_names
port_definition Std.Format.joinSep with_native_code keeping_private_names with_pinned_visibility

port_inductive Std.Format.FlattenAllowability
port_native_records Std.Format.MonadPrettyFormat
port_definition Std.Format.defWidth with_native_code with_pinned_visibility

namespace Omega.Std.Format

private structure SpaceResult where
  foundLine : Bool
  foundFlattenedHardLine : Bool
  space : Nat

private structure WorkItem where
  f : Format
  indent : Int
  activeTags : Nat

private structure WorkGroup where
  fla : FlattenAllowability
  flb : FlattenBehavior
  items : List WorkItem

private structure State where
  out : String
  column : Nat

end Omega.Std.Format

port_private_declaration Std.Format.be.match_8 keeping_private_names
port_private_declaration Std.Format.be.match_6 keeping_private_names
port_definition Std.Format.FlattenAllowability.ctorIdx with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Std.Format.instBEqFlattenAllowability.beq._sparseCasesOn_1 keeping_private_names
port_private_declaration Std.Format.instBEqFlattenAllowability.beq._sparseCasesOn_2 keeping_private_names
port_private_declaration Std.Format.instBEqFlattenAllowability.beq.match_1 keeping_private_names
port_definition Std.Format.instBEqFlattenAllowability.beq with_native_code keeping_private_names with_pinned_visibility
port_definition Std.Format.instBEqFlattenAllowability with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.Std.Format.instBEqFlattenAllowability
port_definition Std.Format.instInhabitedSpaceResult.default with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Std.Format.instInhabitedSpaceResult keeping_private_names
port_private_declaration Std.Format.spaceUptoLine'.match_1 keeping_private_names
port_private_declaration Std.Format.merge keeping_private_names
port_definition Std.Format.below keeping_private_names with_pinned_visibility
port_definition Std.Format.brecOn.go keeping_private_names with_pinned_visibility
port_definition Std.Format.brecOn keeping_private_names with_pinned_visibility
port_private_declaration Std.Format.spaceUptoLine.match_1 keeping_private_names
port_private_declaration Std.Format.spaceUptoLine._f keeping_private_names
port_structural_code private Std.Format.spaceUptoLine on_arg 1 keeping_private_names
port_private_declaration Std.Format.FlattenAllowability.shouldFlatten._sparseCasesOn_1 keeping_private_names
port_private_declaration Std.Format.FlattenAllowability.shouldFlatten.match_1 keeping_private_names
port_definition Std.Format.FlattenAllowability.shouldFlatten with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Std.Format.spaceUptoLine' keeping_private_names
port_private_declaration Std.Format.pushGroup keeping_private_names
port_private_declaration Std.Format.be.match_4 keeping_private_names
port_private_declaration Std.Format.be._sparseCasesOn_1 keeping_private_names
port_private_declaration Std.Format.be.match_1 keeping_private_names
port_private_declaration Std.Format.be keeping_private_names
port_definition Std.Format.prettyM with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Std.Format.instMonadPrettyFormatStateMState.match_1 keeping_private_names
port_private_declaration Std.Format.instMonadPrettyFormatStateMState keeping_private_names
port_definition Std.Format.pretty with_native_code keeping_private_names with_pinned_visibility

/- Open constructor proposition equalities at their pinned types.
Std.Format.align.injEq, Std.Format.append.injEq, Std.Format.group.injEq, Std.Format.nest.injEq,
Std.Format.tag.injEq, Std.Format.text.injEq, Std.Format.FlattenAllowability.allow.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/

port_definition Std.Format.sbracket with_native_code keeping_private_names with_pinned_visibility
port_definition Std.instToFormatFormat with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.Std.instToFormatFormat
port_definition Std.instToFormatString with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.Std.instToFormatString
