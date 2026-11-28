/-
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Control.Lawful.Basic

noncomputable section

@[expose] public section

namespace Omega

/-- Exception computations with separate success and error continuations. -/
def ExceptCpsT (ε : Type u) (m : Type u → Type v) (α : Type u) :=
  (β : Type u) → (α → m β) → (ε → m β) → m β

def ExceptCpsT.runK {m : Type u → Type v} {β ε α : Type u}
    (x : ExceptCpsT ε m α) (ok : α → m β) (error : ε → m β) : m β := x β ok error

end Omega

port_definition ExceptCpsT.instInhabited with_native_code
port_definition ExceptCpsT.instMonad with_native_code
port_alternative_proof ExceptCpsT.instLawfulMonad from OmegaChecks.InitPort.Alternatives.Monad
port_definition ExceptCpsT.instMonadAttach with_native_code
port_definition ExceptCpsT.instMonadExceptOf with_native_code
port_definition ExceptCpsT.lift with_native_code
port_definition ExceptCpsT.instMonadLiftOfMonad with_native_code
port_definition ExceptCpsT.run with_native_code
port_definition ExceptCpsT.runCatch with_native_code
port_proof ExceptCpsT.runCatch_bind_lift
port_proof ExceptCpsT.runCatch_bind_throw
port_proof ExceptCpsT.runCatch_lift by_constructive_casts
port_proof ExceptCpsT.runCatch_pure
port_proof ExceptCpsT.runCatch_throw
port_proof ExceptCpsT.runK_bind_lift
port_proof ExceptCpsT.runK_lift
port_proof ExceptCpsT.runK_pure
port_proof ExceptCpsT.runK_throw
port_proof ExceptCpsT.run_bind_lift
port_proof ExceptCpsT.run_bind_throw
port_proof ExceptCpsT.run_lift
port_proof ExceptCpsT.run_pure
port_proof ExceptCpsT.run_throw
port_proof ExceptCpsT.throw_bind
port_proof ExceptCpsT.lift.eq_1 by_reflexivity
port_proof ExceptCpsT.runCatch.eq_1 by_reflexivity

attribute [instance] Omega.ExceptCpsT.instMonad
attribute [instance] Omega.ExceptCpsT.instLawfulMonad
attribute [instance] Omega.ExceptCpsT.instMonadExceptOf
attribute [instance] Omega.ExceptCpsT.instMonadLiftOfMonad
attribute [instance] Omega.ExceptCpsT.instInhabited
attribute [instance] Omega.ExceptCpsT.instMonadAttach
