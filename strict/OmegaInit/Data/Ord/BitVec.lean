/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel, Paul Reichert, Robin Arnez
-/
module

prelude
public import OmegaInit.Data.Order.Ord
import OmegaInit.Data.BitVec.Lemmas

port_proof BitVec.instTransOrd by_constructive_casts
port_proof BitVec.instLawfulEqOrd by_constructive_casts
attribute [instance] Omega.BitVec.instTransOrd
attribute [instance] Omega.BitVec.instLawfulEqOrd
