/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich, Andrew Kent, Leonardo de Moura
-/
module

prelude
public import OmegaInit.Data.String.Basic
public import OmegaInit.Data.Stream

port_definition instStreamRawChar with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.instStreamRawChar
