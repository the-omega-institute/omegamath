/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.ToString.Basic
public import OmegaInit.Control.State

port_private_declaration EStateM.fromStateM.match_1
port_definition EStateM.fromStateM with_native_code
port_definition EStateM.instMonadAttach.match_1 with_native_code
port_proof EStateM.instMonadAttach._proof_1
port_definition EStateM.instMonadAttach with_native_code
port_definition EStateM.instToStringResult.match_1 with_native_code
port_definition EStateM.instMonadFinally with_native_code
port_definition EStateM.instReprResult.match_1 with_native_code
port_definition EStateM.instReprResult with_native_code
port_definition EStateM.instToStringResult with_native_code
namespace Omega.EStateM

@[irreducible] public protected def orElse' {ε σ α : Type u} {δ : Type u} [Backtrackable δ σ]
    (x₁ x₂ : EStateM ε σ α) (useFirstEx : Bool := Bool.true) : EStateM ε σ α := fun s =>
  let saved := Backtrackable.save s
  Result.casesOn (x₁ s) Result.ok fun e₁ s₁ =>
    Result.casesOn (x₂ (Backtrackable.restore s₁ saved)) Result.ok fun e₂ s₂ =>
      Result.error (Bool.casesOn useFirstEx e₂ e₁) s₂

end Omega.EStateM

attribute [instance] Omega.EStateM.instToStringResult
attribute [instance] Omega.EStateM.instReprResult
attribute [instance] Omega.EStateM.instMonadAttach
attribute [instance] Omega.EStateM.instMonadFinally
