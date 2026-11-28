/-
Copyright (c) 2022 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Markus Himmel
-/
module
prelude
public import OmegaInit.Core

port_native_records PartialEquivBEq
port_proof instSymmEqBoolBeqTrueOfPartialEquivBEq
port_proof BEq.symm

attribute [instance] Omega.instSymmEqBoolBeqTrueOfPartialEquivBEq

port_native_records EquivBEq
port_proof instEquivBEqOfLawfulBEq by_constructive_casts

attribute [instance] Omega.EquivBEq.toPartialEquivBEq Omega.EquivBEq.toReflBEq
attribute [instance 100] Omega.instEquivBEqOfLawfulBEq
