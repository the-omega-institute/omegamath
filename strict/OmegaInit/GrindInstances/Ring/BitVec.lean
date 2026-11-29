/-
Copyright (c) 2025 Lean FRO, LLC. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
import all OmegaInit.Data.BitVec.Basic
public import OmegaInit.Data.BitVec.Lemmas
public import OmegaInit.Grind.Ring.Basic
import OmegaInit.Data.BitVec.Bootstrap

port_proof Lean.Grind.instCommRingBitVec._proof_5 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.instCommRingBitVec._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.instCommRingBitVec._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.instCommRingBitVec._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.instCommRingBitVec._proof_6 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.instCommRingBitVec._proof_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.instCommRingBitVec with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Grind.instIsCharPBitVecHPowNatOfNat by_constructive_rules keeping_private_names with_pinned_visibility

attribute [instance] Omega.Lean.Grind.instCommRingBitVec
attribute [instance] Omega.Lean.Grind.instIsCharPBitVecHPowNatOfNat

/- The pinned private simplifier proofs below conclude equalities between propositions.
The following open declarations use propext in their upstream proofs.
Lean.Grind.instIsCharPBitVecHPowNatOfNat._simp_1
-/
