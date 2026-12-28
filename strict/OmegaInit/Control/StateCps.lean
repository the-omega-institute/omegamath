/-
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Control.Lawful.Basic
public import OmegaInit.Ext

noncomputable section

@[expose] public section

namespace Omega

/-- State-passing computations expressed with a result continuation. -/
def StateCpsT (σ : Type u) (m : Type u → Type v) (α : Type u) :=
  (δ : Type u) → σ → (α → σ → m δ) → m δ

def StateCpsT.runK {α σ : Type u} {m : Type u → Type v} {β : Type u}
    (x : StateCpsT σ m α) (s : σ) (k : α → σ → m β) : m β := x β s k

end Omega

port_definition StateCpsT.instMonad with_native_code
port_alternative_proof StateCpsT.instLawfulMonad from OmegaChecks.InitPort.Alternatives.Monad
port_definition StateCpsT.instMonadAttach with_native_code
port_definition StateCpsT.lift with_native_code
port_definition StateCpsT.instMonadLiftOfMonad with_native_code
port_definition StateCpsT.instMonadStateOf.match_1 with_native_code
port_definition StateCpsT.instMonadStateOf with_native_code
port_definition StateCpsT.run with_native_code
port_definition StateCpsT.run' with_native_code
port_proof StateCpsT.run'_eq
port_proof StateCpsT.runK_bind_get
port_proof StateCpsT.runK_bind_lift
port_proof StateCpsT.runK_bind_modify
port_proof StateCpsT.runK_bind_pure
port_proof StateCpsT.runK_bind_set
port_proof StateCpsT.runK_get
port_proof StateCpsT.runK_lift
port_proof StateCpsT.runK_modify
port_proof StateCpsT.runK_monadLift
port_proof StateCpsT.runK_pure
port_proof StateCpsT.runK_set
port_proof StateCpsT.run_eq

attribute [instance] Omega.StateCpsT.instMonad
attribute [instance] Omega.StateCpsT.instLawfulMonad
attribute [instance] Omega.StateCpsT.instMonadStateOf
attribute [instance] Omega.StateCpsT.instMonadAttach
attribute [instance] Omega.StateCpsT.instMonadLiftOfMonad
