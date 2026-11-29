/-
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
module
prelude
public import OmegaInit.System.IO
public import OmegaInit.Core

port_native_records Lean.Order.PartialOrder
port_proof Lean.Order.PartialOrder.rel_of_eq
port_definition Lean.Order.chain
port_definition Lean.Order.is_sup
port_proof Lean.Order.is_sup_unique
port_definition Lean.Order.is_meet
port_native_records Lean.Order.CCPO, Lean.Order.CompleteLattice
port_definition Lean.Order.empty_chain
port_proof Lean.Order.chain_empty
port_definition Lean.Order.monotone
port_proof Lean.Order.monotone_id
port_proof Lean.Order.monotone_const
port_proof Lean.Order.monotone_compose
port_definition Lean.Order.PartialOrder.noConfusionType
port_definition Lean.Order.PartialOrder.noConfusion
port_definition Lean.Order.PartialOrder.mk.noConfusion
port_definition Lean.Order.PartialOrder.ctorIdx with_native_code
port_definition Lean.Order.CCPO.noConfusionType
port_definition Lean.Order.CCPO.noConfusion
port_definition Lean.Order.CCPO.mk.noConfusion
port_definition Lean.Order.CCPO.ctorIdx with_native_code
port_definition Lean.Order.CompleteLattice.noConfusionType
port_definition Lean.Order.CompleteLattice.noConfusion
port_definition Lean.Order.CompleteLattice.mk.noConfusion
port_definition Lean.Order.CompleteLattice.ctorIdx with_native_code

attribute [instance] Omega.Lean.Order.CCPO.toPartialOrder
attribute [instance] Omega.Lean.Order.CompleteLattice.toPartialOrder
port_proof Lean.Order.chain_conj
port_definition Lean.Order.instPartialOrderUnit with_native_code
attribute [instance] Omega.Lean.Order.instPartialOrderUnit
port_proof Lean.Order.Unit.unit_le
port_proof Lean.Order.instCCPOUnit._proof_1
port_definition Lean.Order.instCCPOUnit with_native_code
attribute [instance] Omega.Lean.Order.instCCPOUnit
port_proof Lean.Order.instCompleteLatticeUnit._proof_1
port_definition Lean.Order.instCompleteLatticeUnit with_native_code
attribute [instance] Omega.Lean.Order.instCompleteLatticeUnit

port_definition Lean.Order.FlatOrder
port_definition Lean.Order.FlatOrder.mk with_native_code
port_definition Lean.Order.FlatOrder.inner with_native_code
port_proof Lean.Order.FlatOrder.mk_inner by_reflexivity
port_proof Lean.Order.FlatOrder.inner_mk by_reflexivity
port_proof Lean.Order.FlatOrder.mk_inj
port_inductive Lean.Order.FlatOrder.rel
port_proof Lean.Order.FlatOrder.instOrder._proof_1
port_proof Lean.Order.FlatOrder.instOrder._proof_2
port_definition Lean.Order.FlatOrder.instOrder with_native_code
attribute [instance] Omega.Lean.Order.FlatOrder.instOrder

/- CCPO.csup and CompleteLattice.sup have to return a value from a mere
existence proof. Each full selector yields selection from every inhabited
subsingleton by taking the empty chain or set (InternalOrder.uniqueChoiceOfChainSup
and uniqueChoiceOfSup). CCPO.csup_spec, csup_le, le_csup, CompleteLattice.sup_spec,
sup_le and le_sup refer to these selectors in their types.

Lean.Order.iterates.sup uses CCPO.csup as the result index. Lean.Order.iterates
and its step, sup, casesOn, rec, recOn, below, below.step, below.sup, below.rec,
below.casesOn and brecOn therefore require a selector in the inductive family.
InternalOrder.ChainIteration.Generated uses any value satisfying is_sup.
Its relation to the pinned predicate is officialIff. Reconstructing the
unrestricted selector and the original family is open. -/

/- The public Lean.Order.flat_csup_eq and Lean.Order.flat_csup_is_sup use Lean.Order.flat_csup. Its specified
behavior selects a nonbottom point whenever the predicate has one, including
predicates that are not chains.
InternalOrder.choiceFromFlatPresence recovers Classical.choice from that behavior.
On chains, FlatSelection.smallChainSelections characterizes the small-universe
supremum law, and eqIffChainLaw characterizes agreement with a certified supremum.
At universe zero propSup returns the bottom and propSupLaw supplies the exact law. -/

port_definition Lean.Order.Example.findF with_native_code with_pinned_visibility

/- Lean.Order.Example.find and Lean.Order.Example.find_eq are open. A total search
satisfying the pinned equation would decide whether any Boolean stream ever returns
true, by InternalOrder.limitedOmniscienceOfSearchEquation. Lean.Order.Example.find_spec
is also open. For such a search its conclusion is equivalent to bounding each
returned index below by the starting index, by InternalOrder.searchSpecIffLowerBound. -/

/- Lean.Order.instMonoBindReaderT and Lean.Order.instMonoBindStateT each imply
dependent function extensionality. For the base monad Id ordered by equality,
right monotonicity makes bind preserve pointwise equality of continuations.
Reading the environment or state as the first action recovers equality of the
functions themselves. The argument works for every proposed target order.
Lean.Order.instMonoBindStateRefT' yields the same conclusion on domains
ST.Ref ω σ in Type. See TransformerBindOrder.reader, state and stateRef.
The three pinned types explicitly pass their respective transformer orders. -/

/- Lean.Order.EST.bot
At the strict public representation OmegaStrictReference.Lean.Order.EST.bot recovers
Classical.choice at universe one from the proposed operation. -/

/- Lean.Order.ImplicationOrder.instCompleteLattice
Every pair related by the pinned instance's rel field is also related by the replacement. The
reduction InternalOrder.propextOfImplicationLattice yields propext. -/

/- Lean.Order.ImplicationOrder.instOrder
Every pair related by the pinned instance's rel field is also related by the replacement. The
reduction InternalOrder.propextOfImplicationOrder yields propext. -/

/- Lean.Order.ReverseImplicationOrder.instCompleteLattice
Every pair related by the pinned instance's rel field is also related by the replacement. The
reduction InternalOrder.propextOfReverseImplicationLattice yields propext. -/

/- Lean.Order.ReverseImplicationOrder.instOrder
Every pair related by the pinned instance's rel field is also related by the replacement. The
reduction InternalOrder.propextOfReverseImplicationOrder yields propext. -/

/- Lean.Order.instCCPOESTOfNonempty and Lean.Order.instCCPOEIOOfNonempty.
Preserving their public pointwise comparisons exposes the data index of FlatOrder.rel
at every world. At error and success type α the index contains an α on either branch.
FlatOrderChoice.fromErrorState recovers small choice using the strict initial world
for the selected region (Unit for EST and IO.RealWorld for EIO). -/

/- Lean.Order.instMonoBindEST and Lean.Order.instMonoBindEIO.
The order family is a data parameter of MonoBind in each official theorem type.
Replacing it by a fresh family changes the type in the public kernel. At equal
error and success type α its public pointwise comparison contains the same
FlatOrder.rel index as the corresponding CCPO above. Forming that subject
with its original order therefore requires small choice. -/
