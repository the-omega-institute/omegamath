/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.ByteArray.Bootstrap
public import OmegaInit.GetElem

port_definition ByteArray.get._auto_1
port_definition ByteArray.get.match_1 with_native_code
port_definition ByteArray.get with_native_code
port_definition ByteArray.instGetElemNatUInt8LtSize with_native_code
attribute [instance] Omega.ByteArray.instGetElemNatUInt8LtSize
