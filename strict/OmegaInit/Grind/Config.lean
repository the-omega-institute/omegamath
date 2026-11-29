/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Core
import OmegaInit.SizeOf

port_native_records Lean.Grind.Config
port_definition Lean.Grind.Config.ctorIdx
port_definition Lean.Grind.Config.noConfusionType
port_definition Lean.Grind.Config.noConfusion
port_definition Lean.Grind.Config.mk.noConfusion
port_definition Lean.Grind.Config._sizeOf_1
port_definition Lean.Grind.Config._sizeOf_inst
port_proof Lean.Grind.Config.mk.inj
port_proof Lean.Grind.Config.mk.sizeOf_spec
port_private_declaration Lean.Grind.instBEqConfig.beq.match_1
port_definition Lean.Grind.instBEqConfig.beq with_native_code
port_definition Lean.Grind.instBEqConfig with_native_code
port_definition Lean.Grind.instInhabitedConfig.default with_native_code
port_definition Lean.Grind.instInhabitedConfig with_native_code
attribute [instance] Omega.Lean.Grind.instInhabitedConfig Omega.Lean.Grind.instBEqConfig

port_native_records Lean.Grind.ConfigInteractive
port_definition Lean.Grind.ConfigInteractive.ctorIdx
port_definition Lean.Grind.ConfigInteractive.noConfusionType
port_definition Lean.Grind.ConfigInteractive.noConfusion
port_definition Lean.Grind.ConfigInteractive.mk.noConfusion
port_definition Lean.Grind.ConfigInteractive._sizeOf_1
port_definition Lean.Grind.ConfigInteractive._sizeOf_inst
port_proof Lean.Grind.ConfigInteractive.mk.inj
port_proof Lean.Grind.ConfigInteractive.mk.sizeOf_spec

port_native_records Lean.Grind.NoopConfig
port_definition Lean.Grind.NoopConfig.ctorIdx
port_definition Lean.Grind.NoopConfig.noConfusionType
port_definition Lean.Grind.NoopConfig.noConfusion
port_definition Lean.Grind.NoopConfig.mk.noConfusion
port_definition Lean.Grind.NoopConfig._sizeOf_1
port_definition Lean.Grind.NoopConfig._sizeOf_inst
port_proof Lean.Grind.NoopConfig.mk.inj
port_proof Lean.Grind.NoopConfig.mk.sizeOf_spec

port_native_records Lean.Grind.CutsatConfig
port_definition Lean.Grind.CutsatConfig.ctorIdx
port_definition Lean.Grind.CutsatConfig.noConfusionType
port_definition Lean.Grind.CutsatConfig.noConfusion
port_definition Lean.Grind.CutsatConfig.mk.noConfusion
port_definition Lean.Grind.CutsatConfig._sizeOf_1
port_definition Lean.Grind.CutsatConfig._sizeOf_inst
port_proof Lean.Grind.CutsatConfig.mk.inj
port_proof Lean.Grind.CutsatConfig.mk.sizeOf_spec

port_native_records Lean.Grind.LinarithConfig
port_definition Lean.Grind.LinarithConfig.ctorIdx
port_definition Lean.Grind.LinarithConfig.noConfusionType
port_definition Lean.Grind.LinarithConfig.noConfusion
port_definition Lean.Grind.LinarithConfig.mk.noConfusion
port_definition Lean.Grind.LinarithConfig._sizeOf_1
port_definition Lean.Grind.LinarithConfig._sizeOf_inst
port_proof Lean.Grind.LinarithConfig.mk.inj
port_proof Lean.Grind.LinarithConfig.mk.sizeOf_spec

port_native_records Lean.Grind.OrderConfig
port_definition Lean.Grind.OrderConfig.ctorIdx
port_definition Lean.Grind.OrderConfig.noConfusionType
port_definition Lean.Grind.OrderConfig.noConfusion
port_definition Lean.Grind.OrderConfig.mk.noConfusion
port_definition Lean.Grind.OrderConfig._sizeOf_1
port_definition Lean.Grind.OrderConfig._sizeOf_inst
port_proof Lean.Grind.OrderConfig.mk.inj
port_proof Lean.Grind.OrderConfig.mk.sizeOf_spec

port_native_records Lean.Grind.GrobnerConfig
port_definition Lean.Grind.GrobnerConfig.ctorIdx
port_definition Lean.Grind.GrobnerConfig.noConfusionType
port_definition Lean.Grind.GrobnerConfig.noConfusion
port_definition Lean.Grind.GrobnerConfig.mk.noConfusion
port_definition Lean.Grind.GrobnerConfig._sizeOf_1
port_definition Lean.Grind.GrobnerConfig._sizeOf_inst
port_proof Lean.Grind.GrobnerConfig.mk.inj
port_proof Lean.Grind.GrobnerConfig.mk.sizeOf_spec

/- The seven constructor equations below identify propositions. Their pinned proofs
use propositional extensionality. The forward field implications are available via
each constructor's inj theorem; the proposition equalities remain open.
   Lean.Grind.Config.mk.injEq
   Lean.Grind.ConfigInteractive.mk.injEq
   Lean.Grind.NoopConfig.mk.injEq
   Lean.Grind.CutsatConfig.mk.injEq
   Lean.Grind.LinarithConfig.mk.injEq
   Lean.Grind.OrderConfig.mk.injEq
   Lean.Grind.GrobnerConfig.mk.injEq
-/
