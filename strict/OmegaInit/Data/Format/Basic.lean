/-
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.String.Bootstrap
public import OmegaInit.Data.Int.Basic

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
