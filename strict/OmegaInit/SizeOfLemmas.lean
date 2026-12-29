/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.Char.Basic
public import OmegaInit.SizeOf
import all OmegaInit.SizeOf
import OmegaInit.Data.Nat.Basic

private theorem finSize (a : Omega.Fin n) :
    Omega.Eq (@Omega.SizeOf.sizeOf _ (Omega.Fin._sizeOf_inst n) a) (Nat.add a.val 1) :=
  Omega.Nat.add_comm 1 a.val

port_proof Fin.sizeOf using finSize

private theorem bitVecSize (a : Omega.BitVec w) :
    Omega.Eq (@Omega.SizeOf.sizeOf _ (Omega.BitVec._sizeOf_inst w) a)
      (Nat.add (@Omega.SizeOf.sizeOf _ (Omega.Fin._sizeOf_inst _) a.toFin) 1) :=
  Omega.Nat.add_comm 1 _

port_proof BitVec.sizeOf using bitVecSize
port_proof Subtype.sizeOf by_constructive_casts

port_alternative_proof UInt8.sizeOf from OmegaChecks.InitPort.Alternatives.Word.Unsigned
port_alternative_proof UInt16.sizeOf from OmegaChecks.InitPort.Alternatives.Word.Unsigned
port_alternative_proof UInt32.sizeOf from OmegaChecks.InitPort.Alternatives.Word.Unsigned
port_alternative_proof UInt64.sizeOf from OmegaChecks.InitPort.Alternatives.Word.Unsigned
port_alternative_proof USize.sizeOf from OmegaChecks.InitPort.Alternatives.Word.Unsigned
port_alternative_proof Char.sizeOf from OmegaChecks.InitPort.Alternatives.Word.Unsigned

port_proof UInt8.toNat.eq_1 by_reflexivity exposing_proof
port_proof UInt16.toNat.eq_1 by_reflexivity exposing_proof
port_proof UInt32.toNat.eq_1 by_reflexivity exposing_proof
port_proof UInt64.toNat.eq_1 by_reflexivity exposing_proof
port_proof USize.toNat.eq_1 by_reflexivity exposing_proof
port_proof Char.toNat.eq_1 by_reflexivity
port_proof SizeOf.sizeOf.congr_simp

attribute [simp] Omega.Fin.sizeOf Omega.BitVec.sizeOf Omega.UInt8.sizeOf Omega.UInt16.sizeOf
  Omega.UInt32.sizeOf Omega.UInt64.sizeOf Omega.USize.sizeOf Omega.Char.sizeOf Omega.Subtype.sizeOf
