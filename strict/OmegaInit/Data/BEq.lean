/-
Copyright (c) 2022 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Markus Himmel
-/
module
prelude
import OmegaInit.Data.Bool
import OmegaInit.SimpLemmas
public import OmegaInit.Core

port_native_records PartialEquivBEq
port_proof instSymmEqBoolBeqTrueOfPartialEquivBEq
port_proof BEq.symm

attribute [instance] Omega.instSymmEqBoolBeqTrueOfPartialEquivBEq

port_native_records EquivBEq
port_proof instEquivBEqOfLawfulBEq by_constructive_casts

attribute [instance] Omega.EquivBEq.toPartialEquivBEq Omega.EquivBEq.toReflBEq
attribute [instance 100] Omega.instEquivBEqOfLawfulBEq

port_proof BEq.comm by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof equivBEq_of_iff_apply_eq from OmegaChecks.InitPort.Alternatives.StringSearch by_constructive_rules keeping_private_names

port_proof bne_comm by_constructive_rules keeping_private_names with_pinned_visibility
