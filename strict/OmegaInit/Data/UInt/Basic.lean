/-
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import OmegaInit.Data.BitVec.Basic
import OmegaInit.Data.UInt.BasicAux

port_definition UInt64.mod with_native_code with_pinned_visibility
port_definition UInt64.lor with_native_code with_pinned_visibility
port_definition UInt64.shiftLeft with_native_code with_pinned_visibility
port_definition instOrOpUInt64 with_native_code with_pinned_visibility
port_definition instShiftLeftUInt64 with_native_code with_pinned_visibility
attribute [instance] Omega.instOrOpUInt64 Omega.instShiftLeftUInt64
