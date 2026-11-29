/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module

prelude
public import OmegaInit.Data.ByteArray.Basic
import OmegaInit.Data.String.Defs
import OmegaInit.Data.UInt.Basic
import OmegaInit.Util

port_definition ByteArray.toUInt64LE! with_native_code with_pinned_visibility
port_definition ByteArray.toUInt64BE! with_native_code with_pinned_visibility
