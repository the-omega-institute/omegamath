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

noncomputable section

public section

namespace Omega

inductive Std.Format.FlattenBehavior where
  | allOrNone
  | fill

end Omega

port_inductive Std.Format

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
