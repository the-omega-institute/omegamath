/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module
prelude
public import OmegaInit.Internal.Order.Basic
public import OmegaInit.Control.Except
public import OmegaInit.Control.Option
public import OmegaInit.Control.State

port_native_records Lean.Order.MonadTail
attribute [instance] Omega.Lean.Order.MonadTail.instCCPO
port_definition Lean.Order.MonadTail.ctorIdx with_native_code
port_definition Lean.Order.MonadTail.noConfusionType
port_definition Lean.Order.MonadTail.noConfusion
port_definition Lean.Order.MonadTail.mk.noConfusion

port_proof ReaderT.bind.eq_1 by_reflexivity
port_proof StateT.bind.eq_1 by_reflexivity
port_proof Lean.Order.instMonadTailExceptT._proof_2
port_proof Lean.Order.instMonadTailExceptT._proof_1
port_definition Lean.Order.instMonadTailExceptT with_native_code
attribute [instance] Omega.Lean.Order.instMonadTailExceptT
port_proof Lean.Order.instMonadTailOptionT._proof_1
port_definition Lean.Order.instMonadTailOptionT with_native_code
attribute [instance] Omega.Lean.Order.instMonadTailOptionT

/- MonadTail.monotone_bind_right has a checked pointwise formulation in the
generated product. Its pinned type refers to the pointwise partial order instOrderPi.
Lean.Order.instMonadTailStateT and Lean.Order.instMonadTailReaderT use instCCPOPi.
TransformerOrder.unitStateTail and unitReaderTail construct the original
transformer orders and bind monotonicity on a one-point state or environment
for any base tail monad. The unrestricted domains remain open.
Lean.Order.instMonadTailStateRefT' uses the ReaderT instance at ST.Ref inputs.
Constructing these three transformer instances at their original types remains open.

For instCCPOSTOfNonempty, instMonadTailId, instMonadTailOption, instMonadTailExcept,
instMonadTailST, instMonadTailBaseIO, instMonadTailESTOfNonempty,
instMonadTailEIOOfNonempty and instMonadTailIO, InitBoundaries.InternalOrder.tailDecisionChains
records the individual reductions from their order instances to excluded middle.
The pinned ST.bot' returns an output whose type contains a chosen bottom value.
InitBoundaries.InternalOrder.familyChoiceOfSTBottom recovers choice from this operation. -/

/- Lean.Order.ST.bot'
At the strict public representation OmegaStrictReference.Lean.Order.ST.bot' recovers
Classical.choice at universe one from the proposed operation. -/

/- Lean.Order.instMonadTailId and Lean.Order.instMonadTailExcept expose the selected
index of FlatOrder.rel through their partial-order comparison, before any two values
are supplied. At arbitrary nonempty α this index yields an α in Id and an
Except Empty α for the exception instance. FlatOrderChoice.fromExcept recovers
an α in the latter case. Preserving either public reduction therefore provides
the full type of Classical.choice on Type u. -/

/- Lean.Order.instCCPOSTOfNonempty, Lean.Order.instMonadTailST, Lean.Order.instMonadTailBaseIO,
Lean.Order.instMonadTailESTOfNonempty and Lean.Order.instMonadTailEIOOfNonempty.
Preserving their public pointwise comparisons exposes the data index of FlatOrder.rel
at each world, independently of the two compared actions. At a strict initial world
the ST result supplies an α. Setting both the EST error and success type to α does
the same in either branch. FlatOrderChoice.fromState and fromErrorState recover
the type of Classical.choice on Type from these indices. -/
