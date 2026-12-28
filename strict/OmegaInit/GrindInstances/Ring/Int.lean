/-
Copyright (c) 2025 Lean FRO, LLC. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Grind.Ring.Basic
public import OmegaInit.Data.Int.Lemmas
public import OmegaInit.Data.Int.Pow
import OmegaInit.Data.Int.DivMod.Lemmas

port_proof Lean.Grind.instCommRingInt._proof_1 by_reflexivity
port_proof Lean.Grind.instCommRingInt._proof_2 by_reflexivity
port_proof Lean.Grind.instCommRingInt._proof_3 by_reflexivity
port_proof Lean.Grind.instCommRingInt._proof_4 by_reflexivity
port_proof Lean.Grind.instCommRingInt._proof_5 by_reflexivity
port_proof Lean.Grind.instCommRingInt._proof_6 by_reflexivity
port_definition Lean.Grind.instCommRingInt with_native_code
attribute [instance] Omega.Lean.Grind.instCommRingInt

namespace Omega.Lean.Grind

public instance instIsCharPIntOfNatNat : IsCharP Int Nat.zero :=
  IsCharP.mk fun {x y} =>
    Iff.intro
      (fun h => (Nat.mod_zero x).trans ((Int.ofNat_inj.mp h).trans (Nat.mod_zero y).symm))
      (fun h => Int.ofNat_inj.mpr ((Nat.mod_zero x).symm.trans (h.trans (Nat.mod_zero y))))

public instance instNoNatZeroDivisorsInt : NoNatZeroDivisors Int :=
  NoNatZeroDivisors.mk fun k _ _ hk h =>
    Int.eq_of_mul_eq_mul_left (fun e => hk (Int.ofNat_inj.mp e)) h

end Omega.Lean.Grind
