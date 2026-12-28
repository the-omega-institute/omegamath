/-
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Hendrix, Wojciech Nawrocki, Leonardo de Moura, Mario Carneiro, Alex Keizer, Harun Khan, Abdalrhman M Mohamed
-/
module
prelude
public import OmegaInit.Tactics
import OmegaInit.Data.Nat.Basic

port_definition BitVec.instOfNat with_native_code
attribute [instance] Omega.BitVec.instOfNat
port_proof BitVec.isLt
port_definition BitVec.ofNatClamp with_native_code
port_definition BitVec.add with_native_code
port_definition BitVec.instAdd with_native_code
attribute [instance] Omega.BitVec.instAdd
port_definition BitVec.sub with_native_code
port_definition BitVec.instSub with_native_code
attribute [instance] Omega.BitVec.instSub
