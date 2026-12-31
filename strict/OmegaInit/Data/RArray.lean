/-
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
module
prelude
public import OmegaInit.GetElem

port_inductive Lean.RArray
port_constructor_eliminators Lean.RArray
port_definition Lean.RArray.get
port_structural_code Lean.RArray.get on_arg 2 using
  fun {α} a n => Omega.Lean.RArray.casesOn (motive := fun _ => α) a
    (fun x => x)
    (fun p l r => Bool.casesOn (motive := fun _ => α) (Nat.ble p n)
      (Omega.Lean.RArray.get l n) (Omega.Lean.RArray.get r n))

port_definition Lean.RArray.below
port_definition Lean.RArray.brecOn.go
port_definition Lean.RArray.brecOn
port_definition Lean.RArray.getImpl.match_1
port_definition Lean.RArray.size._f
port_definition Lean.RArray.size
port_structural_code Lean.RArray.size on_arg 2
port_alternative_definition Lean.RArray.getImpl from OmegaChecks.InitPort.Alternatives.Array
port_proof Lean.RArray.get_eq_getImpl by_reflexivity
port_proof Lean.RArray.getImpl.eq_1 by_reflexivity
port_definition Lean.RArray.noConfusionType
port_definition Lean.RArray.noConfusion
port_definition Lean.RArray.leaf.noConfusion
port_proof Lean.RArray.leaf.inj
port_definition Lean.RArray.branch.noConfusion
port_proof Lean.RArray.branch.inj

/- Open original types. Lean.RArray.leaf.injEq and Lean.RArray.branch.injEq
identify the constructor equality proposition with the field equality proposition.
Both pinned proofs use propext. -/

port_definition Lean.RArray._sizeOf_1 keeping_private_names with_pinned_visibility
port_definition Lean.RArray._sizeOf_inst keeping_private_names with_pinned_visibility
