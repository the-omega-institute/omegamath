/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Control.Lawful
public import OmegaInit.Control.Basic
public import OmegaInit.Data.List.Basic
public import OmegaInit.Data.Nat.Bitwise.Basic
import all OmegaInit.Data.Nat.Bitwise.Basic

port_definition List.mapM.match_1 with_native_code
port_definition List.mapM.loop._f
port_definition List.mapM.loop
port_structural_code List.mapM.loop on_arg 6
port_definition List.mapM with_native_code
port_definition List.forM.match_1 with_native_code
port_definition List.forM._f
port_definition List.forM
port_structural_code List.forM on_arg 4
port_definition List.mapA._f
port_definition List.mapA
port_structural_code List.mapA on_arg 6
port_definition List.forA._f
port_definition List.forA
port_structural_code List.forA on_arg 4

port_definition List.zipWithM._sparseCasesOn_1
port_definition List.zipWithM.match_1 with_native_code
port_definition List.zipWithM.loop._f
port_definition List.zipWithM.loop
port_structural_code List.zipWithM.loop on_arg 7
port_definition List.zipWithM with_native_code

port_definition List.filterAuxM._f
port_definition List.filterAuxM
port_structural_code List.filterAuxM on_arg 5
port_definition List.filterM with_native_code
port_definition List.filterRevM with_native_code
port_definition List.filterMapM.match_1 with_native_code
port_definition List.filterMapM.loop._f
port_definition List.filterMapM.loop
port_structural_code List.filterMapM.loop on_arg 6
port_definition List.filterMapM with_native_code
port_definition List.flatMapM.match_1 with_native_code
port_definition List.flatMapM.loop._f
port_definition List.flatMapM.loop
port_definition List.flatMapM

port_definition List.foldlM.match_1 with_native_code
port_definition List.foldlM._f
port_definition List.foldlM
port_structural_code List.foldlM on_arg 7
port_proof List.foldlM_nil by_reflexivity
port_proof List.foldlM_cons by_reflexivity
port_definition List.foldrM with_native_code
port_proof List.foldrM_nil by_reflexivity

port_definition List.firstM._f
port_definition List.firstM
port_structural_code List.firstM on_arg 6
port_definition List.anyM._f
port_alternative_definition List.anyM from OmegaChecks.InitPort.Alternatives.BoolSearch with_recursor_code
port_definition List.allM._f
port_alternative_definition List.allM from OmegaChecks.InitPort.Alternatives.BoolSearch with_recursor_code

port_definition List.findM?._f
port_alternative_definition List.findM? from OmegaChecks.InitPort.Alternatives.BoolSearch with_recursor_code
port_definition List.findSomeM?._f
port_definition List.findSomeM?
port_structural_code List.findSomeM? on_arg 6
port_definition List.findSomeM?_cons.match_1 with_native_code
port_proof List.findSomeM?_nil by_reflexivity
port_proof List.findSomeM?_cons by_reflexivity

port_definition List.forIn'.loop.match_1 with_native_code
port_definition List.forIn'.loop.match_3 with_native_code
port_definition List.forIn'.loop.match_5 with_native_code
port_proof List.forIn'._proof_1
port_proof List.forIn'._proof_2
port_proof List.forIn'._proof_3
port_definition List.forIn'.loop._f
port_definition List.forIn'.loop
port_structural_code List.forIn'.loop on_arg 7
port_definition List.forIn' with_native_code
port_definition List.instForIn'InferInstanceMembershipOfMonad with_native_code
port_proof List.forIn'_eq_forIn' by_reflexivity
port_proof List.forIn'_nil by_reflexivity
port_proof List.forIn_nil by_reflexivity
port_definition List.instForMOfMonad with_native_code
port_proof List.forM_eq_forM by_reflexivity
port_proof List.forM_nil by_reflexivity
port_proof List.forM_cons by_reflexivity
port_definition List.instFunctor with_native_code
attribute [instance] Omega.List.instForIn'InferInstanceMembershipOfMonad Omega.List.instForMOfMonad Omega.List.instFunctor

/- Open: the pinned proof of List.findM?_eq_findSomeM? uses bind_map_left and
function extensionality. Even on [()] its statement equates the reader that branches directly on the Boolean
with the reader that first tags the result with Option. -/

public theorem Omega.List.forIn'.loop._proof_1 {α : Type u} (as : Omega.List α) (a : α) (as' : Omega.List α)
    (h : Omega.Exists (fun bs => Omega.Eq (Omega.List.append bs (Omega.List.cons a as')) as)) :
    Omega.Exists (fun bs => Omega.Eq (Omega.List.append bs as') as) :=
  Omega.Exists.elim h (fun bs e => Omega.Exists.intro
    (Omega.List.append bs (Omega.List.cons a Omega.List.nil)) (Omega.List.forIn'._proof_2 as a as' bs e))

port_alternative_proof List.findSomeM?_pure from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_proof List.findSome?_eq_findSomeM? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findSome?.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findSome?.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldlM.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldlM.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.idRun_findSomeM? by_constructive_rules keeping_private_names with_pinned_visibility

private theorem findMPure {α : Type} {m : Type → Type u} [Omega.Monad m] [Omega.LawfulMonad m]
    (p : α → Bool) (xs : Omega.List α) :
    Eq (Omega.List.findM? (m := m) (fun x => Omega.Pure.pure (p x)) xs)
      (Omega.Pure.pure (Omega.List.find? p xs)) :=
  let search := Omega.List.findM? (m := m) (fun x => Omega.Pure.pure (p x))
  Omega.List.rec (motive := fun xs => Eq (search xs) (Omega.Pure.pure (Omega.List.find? p xs)))
    (by with_unfolding_all exact Eq.refl _) (fun x xs ih =>
      let branch := fun b => @Omega.ite (m (Omega.Option α)) (Eq b Bool.true)
        (Omega.instDecidableEqBool b Bool.true) (Omega.Pure.pure (Omega.Option.some x)) (search xs)
      let result := fun b => Omega.List.filter.match_1 (fun _ => Omega.Option α) b
        (fun _ => Omega.Option.some x) (fun _ => Omega.List.find? p xs)
      have searchCons : Eq (search (Omega.List.cons x xs))
          (Omega.Bind.bind (Omega.Pure.pure (p x)) branch) := by
        with_unfolding_all exact Eq.refl _
      have findCons : Eq (Omega.List.find? p (Omega.List.cons x xs)) (result (p x)) :=
        Omega.List.find?_cons
      searchCons.trans ((Omega.pure_bind (p x) branch).trans
        ((Bool.casesOn (motive := fun b => Eq (branch b) (Omega.Pure.pure (result b)))
          (p x) ih (Eq.refl _)).trans (congrArg (Omega.Pure.pure (f := m)) findCons.symm)))) xs

port_proof List.findM?_pure using findMPure
port_proof List.idRun_findM? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findSome?.eq_def by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_proof List.foldlM.eq_def by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility

port_defeq_tags
port_direct_simp_rules

port_grind_pattern List.foldlM_nil
port_grind_pattern List.foldlM_cons
port_grind_pattern List.foldrM_nil
port_grind_pattern List.idRun_findM?
port_grind_pattern List.findSomeM?_nil
port_grind_pattern List.findSomeM?_cons
port_grind_pattern List.idRun_findSomeM?
port_grind_pattern List.forIn'_eq_forIn'
port_grind_pattern List.forIn'_nil
port_grind_pattern List.forIn_nil
port_grind_pattern List.forM_eq_forM
port_grind_pattern List.forM_nil
port_grind_pattern List.forM_cons
