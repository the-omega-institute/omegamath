/-
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich, Leonardo de Moura, Mario Carneiro
-/
module
prelude
public import OmegaInit.Control.Id
public import OmegaInit.Core

port_proof Id.ext by_reflexivity
port_proof Id.ext_iff by_reflexivity
port_proof Function.const.eq_1 by_reflexivity

port_native_records LawfulFunctor
port_proof LawfulApplicative._proof_1 by_constructive_casts
port_native_records LawfulApplicative
port_proof LawfulMonad._proof_1
/- Both omitted default proofs rewrite under an arbitrary monadic continuation using
function extensionality. Constructing these defaults without that step remains open.
Instances can supply the seq_pure and seq_assoc fields directly. -/
port_native_records LawfulMonad except_defaults
  LawfulMonad.seq_pure._default, LawfulMonad.seq_assoc._default

namespace Omega
public section
export LawfulFunctor (map_const id_map comp_map)
export LawfulApplicative (seqLeft_eq seqRight_eq pure_seq map_pure seq_pure seq_assoc)
export LawfulMonad (bind_pure_comp bind_map pure_bind bind_assoc)
end
end Omega

attribute [instance] Omega.LawfulApplicative.toLawfulFunctor
attribute [instance] Omega.LawfulMonad.toLawfulApplicative

port_proof bind_pure by_constructive_casts
port_proof bind_pure_unit by_constructive_casts
port_proof id_map' by_constructive_casts
port_proof map_eq_pure_bind by_constructive_casts
port_proof monadLift_self by_constructive_casts
port_proof pure_id_seq by_constructive_casts
port_proof pure_seqRight by_constructive_casts
port_proof pure_unit_seqLeft by_constructive_casts
port_proof Functor.map_map by_constructive_casts
port_proof seqLeft_pure by_constructive_casts
port_proof seq_eq_bind_map by_constructive_casts
port_alternative_proof seqRight_eq_bind from OmegaChecks.InitPort.Alternatives.Monad
port_proof seqRight_pure_unit by_constructive_casts
port_proof seq_eq_bind by_constructive_casts
port_proof Functor.map_unit by_constructive_casts
port_alternative_proof Id.instLawfulMonad from OmegaChecks.InitPort.Alternatives.IteratorSlice
port_proof Id.pure_run by_constructive_casts
port_proof Id.run_bind by_constructive_casts
port_proof Id.run_map by_constructive_casts
port_proof Id.run_pure by_constructive_casts
port_proof Id.run_seq by_constructive_casts
port_proof Id.run_seqLeft by_constructive_casts
port_proof Id.run_seqRight by_constructive_casts
port_proof LawfulMonad.map_map by_constructive_casts
port_proof LawfulMonad.map_pure' by_constructive_casts

attribute [instance] Omega.Id.instLawfulMonad

/- In Extensionality, dependentFunextFromBindCongr and dependentFunextFromMapCongr
specialize bind_congr and map_congr to recover dependent function extensionality.
TransformerLaws.funextFromMapBind and fromMonadConstructor do the same for map_bind
and LawfulMonad.mk'. The unrestricted bind_map_left and seqLeft_eq_bind remain open.
Their pinned proofs rewrite inside the continuation passed to bind. -/
