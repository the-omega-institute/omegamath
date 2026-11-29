/-
Copyright (c) 2023 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Hendrix, Harun Khan, Alex Keizer, Abdalrhman M Mohamed, Siddharth Bhat, Luisa Cicolini
-/
module
prelude
public import OmegaInit.Data.BitVec.Basic
import OmegaInit.Data.BitVec.Bootstrap
import OmegaInit.Data.Nat.Bitwise.Lemmas
import OmegaInit.Data.Nat.Div.Basic

port_proof BitVec.lt_def by_constructive_casts
port_proof BitVec.toNat_zero by_reflexivity
port_proof BitVec.toNat_pos by_constructive_casts
private theorem Omega.BitVec.positiveIffNonzero {n : Nat} (x : Omega.BitVec n) :
    Omega.Iff (Nat.lt 0 x.toNat) (Omega.Ne x (Omega.BitVec.ofNat n 0)) :=
  Omega.Iff.intro
    (fun hp hz => Nat.ne_of_gt hp (congrArg Omega.BitVec.toNat hz))
    (fun nz => Omega.Nat.pos_of_ne_zero (fun h => nz (Omega.BitVec.eq_of_toNat_eq h)))

port_proof BitVec.pos_iff_ne_zero using Omega.BitVec.positiveIffNonzero

port_alternative_proof BitVec.extractLsb'_append_eq_right from OmegaChecks.InitPort.Alternatives.FloatPacking
