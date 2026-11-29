/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Core

port_alternative_definition Void.nonemptyType from OmegaChecks.InitPort.Alternatives.StateToken
port_definition Void with_native_code
port_proof Void.instNonempty
attribute [instance] Omega.Void.instNonempty
port_native_records ST.Out
port_definition ST with_native_code
port_private_declaration ST.bind.match_1
port_definition ST.bind with_native_code
port_definition ST.pure with_native_code
attribute [always_inline, inline] Omega.ST.bind Omega.ST.pure
