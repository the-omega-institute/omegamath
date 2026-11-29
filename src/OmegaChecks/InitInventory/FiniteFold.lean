/-
Copyright (c) 2023 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module
public import OmegaChecks.InitInventory.TransformerLaws
meta import OmegaChecks.InitInventory.Replay
import all Init.Data.Fin.Fold

/-! Each of the four pinned monadic fold equations implies dependent function extensionality.
The fold bodies follow Init.Data.Fin.Fold with constructive termination proofs. -/

public section

namespace OmegaChecks.InitBoundaries.TransformerLaws.FiniteFold.Pinned
universe u v

private def right [Monad m] (n : Nat) (f : Fin n → α → m α) (init : α) : m α :=
  loop ⟨n, Nat.le_refl n⟩ init where
  loop : {i // i ≤ n} → α → m α
  | ⟨0, _⟩, x => pure x
  | ⟨i + 1, h⟩, x => f ⟨i, h⟩ x >>= loop ⟨i, Nat.le_of_lt h⟩
  termination_by a _ => a
  decreasing_by exact Nat.add_lt_add_left (Nat.lt_succ_self i) 1

private theorem decrease (n i : Nat) (h : i < n) : n - (i + 1) < n - i := by
  induction n generalizing i with
  | zero => exact (Nat.not_lt_zero i h).elim
  | succ n ih =>
    cases i with
    | zero => exact Nat.lt_succ_self n
    | succ i =>
      rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
      exact ih i (Nat.lt_of_succ_lt_succ h)

private def left [Monad m] (n : Nat) (f : α → Fin n → m α) (init : α) : m α := loop init 0 where
  loop (x : α) (i : Nat) : m α := do
    if h : i < n then f x ⟨i, h⟩ >>= (loop · (i + 1)) else pure x
  termination_by n - i
  decreasing_by exact decrease n i h

private theorem successorNonzero (n : Nat) : NeZero (n + 1) := ⟨Nat.noConfusion⟩

/- Validate the complete source signature after replacing the fold and the proof at the zero index. -/
open Lean Meta Elab Term in
local elab "foldRule% " t:term : term => withExporting (isExporting := false) do
  let rule ← instantiateMVars (← inferType (← elabTerm t none))
  let clean := rule.replace fun
    | .const ``Fin.foldlM us => some (mkConst ``left us)
    | .const ``Fin.foldrM us => some (mkConst ``right us)
    | .const ``Nat.instNeZeroSucc _ => some (mkConst ``successorNonzero)
    | _ => none
  unless Kernel.isDefEqGuarded (← getEnv) {} rule clean do
    throwError "finite fold differs from its pinned rule"
  return clean

private theorem twoSteps {α : Sort u} {rel : α → α → Prop} {C : α → Sort v}
    (wf : WellFounded rel) (f : ∀ a, (∀ b, rel b a → C b) → C a) :
    (wf.fix f) = fun a => f a (fun b _ => f b (fun c _ => wf.fix f c)) := by
  let two (a : α) : Acc rel a := Acc.intro a (fun b _ => Acc.intro b (fun c _ => wf.apply c))
  calc
    _ = (fun a => WellFounded.fixF f a (two a)) := rfl
    _ = _ := rfl

private theorem rightZero {m : Type u → Type v} [Monad m] {T : Type u} (s : T → m T) :
    right 0 (fun _ x => s x) = pure := by
  delta right right.loop right.loop._unary
  rw [twoSteps]

private theorem rightOne {m : Type u → Type v} [Monad m] {T : Type u} (s : T → m T) :
    right 1 (fun _ x => s x) = fun x => s x >>= pure := by
  delta right right.loop right.loop._unary
  rw [twoSteps]

theorem leftSuccessor (rule : foldRule% @Fin.foldlM_succ_last.{max 1 u v, max 1 u v}) :
    type_of% @funext.{u,v} := by
  apply funextOfMoveUnit
  intro m _ _ T s
  with_unfolding_all exact @rule m T 0 _ _ (fun x _ => s x)

theorem leftAddition (rule : foldRule% @Fin.foldlM_add.{max 1 u v, max 1 u v}) :
    type_of% @funext.{u,v} := by
  apply funextOfRepeatUnit
  intro m _ _ T s
  with_unfolding_all exact @rule m T 1 0 _ _ (fun x _ => s x)

theorem rightSuccessor (rule : foldRule% @Fin.foldrM_succ.{max 1 u v, max 1 u v}) :
    type_of% @funext.{u,v} := by
  apply funextOfMoveUnit
  intro m _ _ T s
  have e := @rule m 0 T _ _ (fun _ x => s x)
  change right 1 (fun _ x => s x) = fun x => right 0 (fun _ x => s x) x >>= s at e
  rwa [rightOne, rightZero] at e

theorem rightAddition (rule : foldRule% @Fin.foldrM_add.{max 1 u v, max 1 u v}) :
    type_of% @funext.{u,v} := by
  apply funextOfRepeatUnit
  intro m _ _ T s
  have e := @rule m 0 1 T _ _ (fun _ x => s x)
  change right 1 (fun _ x => s x) = fun x => right 1 (fun _ x => s x) x >>= right 0 (fun _ x => s x) at e
  rwa [rightOne, rightZero] at e

open Lean in
run_cmd
  let official ← importModules #[{module := `OmegaChecks.InitInventory.TransformerLaws, importAll := true}] {} (level := .private)
  discard <| replayBoundaryDependencies official (← getEnv)
    [``leftSuccessor, ``leftAddition, ``rightSuccessor, ``rightAddition]

end OmegaChecks.InitBoundaries.TransformerLaws.FiniteFold.Pinned
