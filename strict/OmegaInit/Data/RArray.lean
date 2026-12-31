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
port_proof Lean.RArray.brecOn.eq
port_definition Lean.RArray.getImpl.match_1
port_definition Lean.RArray.size._f
port_definition Lean.RArray.size
port_structural_code Lean.RArray.size on_arg 2
port_alternative_definition Lean.RArray.getImpl from OmegaChecks.InitPort.Alternatives.Array
port_proof Lean.RArray.get_eq_getImpl by_reflexivity
port_proof Lean.RArray.getImpl.eq_1 by_reflexivity

namespace Omega.Lean.RArray

-- The strict getImpl calls get, whose branch test is Nat.ble p n.
private theorem getImplUnfold {α : Type u} (a : RArray α) (n : Nat) :
    Eq (getImpl a n)
      (getImpl.match_1 (fun _ => α) a id
        (fun p l r => @Omega.ite α (Omega.Nat.lt n p) (Omega.Nat.decLt n p)
          (getImpl l n) (getImpl r n))) := by
  cases a with
  | leaf x => exact getImpl.eq_1 n x
  | branch p l r =>
    with_unfolding_all
      change Eq (Bool.rec (getImpl l n) (getImpl r n) (Nat.ble p n))
        (@Omega.ite α (Omega.Nat.lt n p) (Omega.Nat.decLt n p) (getImpl l n) (getImpl r n))
    cases h : Nat.ble p n with
    | false =>
      have hn : Omega.Nat.lt n p :=
        Omega.Nat.lt_of_not_le (fun hp => Omega.Bool.ne_false_of_eq_true (Omega.Nat.ble_eq_true_of_le hp) h)
      exact (Omega.ite_eq_left hn).symm
    | true =>
      have hn : Not (Omega.Nat.lt n p) := Omega.Nat.not_lt_of_le (Omega.Nat.le_of_ble_eq_true h)
      exact (Omega.ite_eq_right hn).symm

end Omega.Lean.RArray

port_proof Lean.RArray.getImpl.eq_def using Omega.Lean.RArray.getImplUnfold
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

port_proof Lean.RArray.leaf.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.RArray.branch.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_direct_simp_rules
