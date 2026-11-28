/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module
prelude
public import OmegaInit.Control.Except
public import OmegaInit.Control.Option

port_definition BreakT with_native_code
port_definition ContinueT with_native_code
port_definition EarlyReturnT with_native_code
port_definition Break.runK.match_1 with_native_code
port_definition Break.runK with_native_code
port_definition BreakT.break with_native_code
port_definition Continue.runK with_native_code
port_definition ContinueT.continue with_native_code
port_definition EarlyReturn.runK with_native_code
port_definition EarlyReturnT.return with_native_code
