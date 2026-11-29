/-
Copyright (c) 2023 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Hendrix, Harun Khan, Alex Keizer, Abdalrhman M Mohamed, Siddharth Bhat
-/
module
prelude
public import OmegaInit.Data.BitVec.Basic

port_proof BitVec.eq_of_toNat_eq by_constructive_casts
port_proof BitVec.toNat_ofNat by_reflexivity
