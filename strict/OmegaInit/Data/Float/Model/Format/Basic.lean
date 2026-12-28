/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
module
prelude
public import OmegaInit.Data.Nat.Log2
public import OmegaInit.Data.Int.Basic
public import OmegaInit.Tactics
import OmegaInit.SizeOf

port_definition Float.Model.Format.hm._autoParam
port_definition Float.Model.Format.he._autoParam
port_native_records Float.Model.Format
port_definition Float.Model.Format.ctorIdx
port_definition Float.Model.Format.noConfusionType
port_definition Float.Model.Format.noConfusion
port_definition Float.Model.Format.mk.noConfusion
port_definition Float.Model.Format._sizeOf_1
port_definition Float.Model.Format._sizeOf_inst
port_proof Float.Model.Format.mk.inj
port_proof Float.Model.Format.mk.sizeOf_spec
port_definition Float.Model.totalExponent with_native_code
port_proof Float.Model.Format.binary32._proof_1 by_constructive_casts
port_proof Float.Model.Format.binary32._proof_2 by_constructive_casts
port_proof Float.Model.Format.binary64._proof_1 by_constructive_casts
port_proof Float.Model.Format.binary64._proof_2 by_constructive_casts
port_definition Float.Model.Format.binary32 with_native_code
port_definition Float.Model.Format.binary64 with_native_code
port_definition Float.Model.Format.numBits with_native_code
port_definition Float.Model.Format.mantissaBits with_native_code
port_definition Float.Model.Format.exponentBias with_native_code
port_definition Float.Model.Format.minExponent with_native_code
port_definition Float.Model.Format.targetExponent with_native_code

/- Open: Float.Model.Format.mk.injEq equates constructor equality with a
conjunction of field equalities. The pinned proof uses propositional
extensionality. Format.mk.inj gives the forward implication. -/
