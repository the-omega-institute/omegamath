/-
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
module
prelude
public import OmegaInit.System.IO
public import OmegaInit.Control.State
public import OmegaInit.Control.StateRef
import all OmegaInit.Control.StateRef
public import OmegaInit.Core
public import OmegaInit.Data.Option.Basic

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

attribute [local instance] Omega.Lean.Order.CCPO.toPartialOrder
attribute [local instance] Omega.Lean.Order.CompleteLattice.toPartialOrder
port_proof Lean.Order.chain_conj
port_definition Lean.Order.instPartialOrderUnit with_native_code
attribute [local instance] Omega.Lean.Order.instPartialOrderUnit
port_proof Lean.Order.Unit.unit_le
port_proof Lean.Order.instCCPOUnit._proof_1
port_definition Lean.Order.instCCPOUnit with_native_code
attribute [local instance] Omega.Lean.Order.instCCPOUnit
port_proof Lean.Order.instCompleteLatticeUnit._proof_1
port_definition Lean.Order.instCompleteLatticeUnit with_native_code
attribute [local instance] Omega.Lean.Order.instCompleteLatticeUnit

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
attribute [local instance] Omega.Lean.Order.FlatOrder.instOrder

/- Lean.Order.CCPO.csup and Lean.Order.CompleteLattice.sup select a supremum
from a proof of existence. On occupied subsingletons either full selector
recovers unique choice (InternalOrder.uniqueChoiceOfChainSup and uniqueChoiceOfSup).
The same reduction applies to Lean.Order.bot, Lean.Order.inf, Lean.Order.lfp,
Lean.Order.lfp_monotone, Lean.Order.fix, Lean.Order.fun_csup, Lean.Order.fun_sup,
Lean.Order.prod_csup and Lean.Order.prod_sup.

The public statements of Lean.Order.CCPO.csup_spec, Lean.Order.CCPO.csup.congr_simp,
Lean.Order.CompleteLattice.sup_spec, Lean.Order.csup_le, Lean.Order.le_csup,
Lean.Order.csup_conj, Lean.Order.sup_le, Lean.Order.le_sup, Lean.Order.bot_le,
Lean.Order.inf_le, Lean.Order.le_inf and Lean.Order.inf_spec use the chosen values.
Lean.Order.fun_csup_eq, Lean.Order.fun_csup_is_sup, Lean.Order.fun_sup_eq,
Lean.Order.fun_sup_is_sup, Lean.Order.prod_csup_eq, Lean.Order.prod_csup_is_sup
and Lean.Order.prod_sup_is_sup also refer to the function or product selectors.

Lean.Order.iterates.sup has the selected chain supremum as its result index.
Lean.Order.iterates, Lean.Order.iterates.step, Lean.Order.iterates.casesOn,
Lean.Order.iterates.rec, Lean.Order.iterates.recOn, Lean.Order.iterates.below,
Lean.Order.iterates.below.step, Lean.Order.iterates.below.sup,
Lean.Order.iterates.below.rec, Lean.Order.iterates.below.casesOn and
Lean.Order.iterates.brecOn require that family. Lean.Order.chain_iterates and
Lean.Order.rel_f_of_iterates refer to the same predicate. ChainIteration.Generated
allows any certified chain supremum and officialIff relates it to the pinned predicate.

Lean.Order.fix_eq, Lean.Order.fix_induct, Lean.Order.lfp_fix,
Lean.Order.lfp_monotone_fix, Lean.Order.lfp_postfixed, Lean.Order.lfp_prefixed,
Lean.Order.lfp_le_of_le, Lean.Order.lfp_le_of_le_meet,
Lean.Order.lfp_le_of_le_meet_monotone and Lean.Order.lfp_le_of_le_monotone
state laws about the selected fixed points. The unrestricted statements remain open. -/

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

/- For Lean.Order.instOrderPi, Lean.Order.instCCPOPi, Lean.Order.instCompleteLatticePi,
Lean.Order.instPartialOrderReaderT and Lean.Order.instPartialOrderStateT, preserving
the specified pointwise comparisons yields function extensionality by antisymmetry.
For Lean.Order.instPartialOrderStateRefT' the precise restricted principle is
extensionality on functions out of ST.Ref. TransformerOrder.refExtOfOrder derives
it and refOrder constructs the pinned pointwise relation under that principle.

Lean.Order.instCCPOReaderT, Lean.Order.instCCPOStateT and Lean.Order.instCCPOStateRefT'
use function spaces with constant codomain. TransformerOrder.complete constructs
a pointwise CCPO from extensionality on that function space and selected scalar
chain suprema. TransformerOrder.unitComplete covers one-point domains using only
the scalar CCPO's original existence premise. Lean.Order.admissible_apply and
Lean.Order.admissible_pi_apply refer to the full function-space instance.

Lean.Order.admissible_or for closure under certified chain suprema yields weak
excluded middle. The flat-order closure principles for Lean.Order.admissible_flatOrder
and Lean.Order.Option.admissible_eq_some yield excluded middle (InternalOrder.flatAdmissibleIffEM
and someAdmissibleIffEM). Lean.Order.instCCPOOption, Lean.Order.FlatOrder.instCCPO
and Lean.Order.instCCPOIO yield excluded middle on decision chains. Lean.Order.instMonoBindIO
requires the IO order as an argument in its original type. -/

port_proof Lean.Order.instOrderPi._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_native_records Lean.Order.MonoBind

port_alternative_proof Lean.Order.monotone_apply from OmegaChecks.InitPort.Alternatives.InternalOrder with_equivalent_type
port_alternative_proof Lean.Order.monotone_of_monotone_apply from OmegaChecks.InitPort.Alternatives.InternalOrder with_equivalent_type
port_alternative_proof Lean.Order.monotone_bind from OmegaChecks.InitPort.Alternatives.InternalOrder with_equivalent_type
port_alternative_proof Lean.Order.monotone_dite from OmegaChecks.InitPort.Alternatives.InternalOrder with_equivalent_type
port_alternative_proof Lean.Order.chain_apply from OmegaChecks.InitPort.Alternatives.InternalOrder with_equivalent_type
port_alternative_proof Lean.Order.is_meet_pi from OmegaChecks.InitPort.Alternatives.InternalOrder with_equivalent_type
port_alternative_proof Lean.Order.monotone_readerTRun from OmegaChecks.InitPort.Alternatives.InternalOrder with_equivalent_type
port_alternative_proof Lean.Order.monotone_stateTRun from OmegaChecks.InitPort.Alternatives.InternalOrder with_equivalent_type
port_alternative_proof Lean.Order.monotone_stateRefT'Run from OmegaChecks.InitPort.Alternatives.InternalOrder with_equivalent_type

port_definition Lean.Order.ImplicationOrder keeping_private_names with_pinned_visibility
port_proof Lean.Order.instPartialOrderPProd._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Order.instPartialOrderPProd._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Order.instPartialOrderPProd._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Order.instPartialOrderPProd with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Order.PProd.chain.fst keeping_private_names with_pinned_visibility
port_private_declaration Lean.Order.PProd.chain.chain_fst.match_1_1 by_constructive_rules keeping_private_names
port_proof Lean.Order.PProd.chain.chain_fst by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Order.PProd.chain.snd keeping_private_names with_pinned_visibility
port_private_declaration Lean.Order.PProd.chain.chain_snd.match_1_1 by_constructive_rules keeping_private_names
port_proof Lean.Order.PProd.chain.chain_snd by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Order.PProd.fst keeping_private_names with_pinned_visibility
port_proof Lean.Order.PProd.monotone_fst by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Order.PProd.monotone_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Order.PProd.monotone_snd by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Order.PProd.snd keeping_private_names with_pinned_visibility
port_definition Lean.Order.ReverseImplicationOrder keeping_private_names with_pinned_visibility
port_alternative_definition Lean.Order.admissible from OmegaChecks.InitPort.Alternatives.InternalOrder keeping_private_names
port_alternative_proof Lean.Order.admissible_and from OmegaChecks.InitPort.Alternatives.InternalOrder by_constructive_rules keeping_private_names
port_alternative_proof Lean.Order.admissible_const_true from OmegaChecks.InitPort.Alternatives.InternalOrder by_constructive_rules keeping_private_names
port_alternative_proof Lean.Order.admissible_pi from OmegaChecks.InitPort.Alternatives.InternalOrder by_constructive_rules keeping_private_names
port_alternative_proof Lean.Order.instCCPOPProd._proof_1 from OmegaChecks.InitPort.Alternatives.InternalOrder by_constructive_rules keeping_private_names
port_definition Lean.Order.instCCPOPProd with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Order.admissible_pprod_fst from OmegaChecks.InitPort.Alternatives.InternalOrder by_constructive_rules keeping_private_names
port_alternative_proof Lean.Order.admissible_pprod_snd from OmegaChecks.InitPort.Alternatives.InternalOrder by_constructive_rules keeping_private_names
port_definition Lean.Order.instCCPOExceptT with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Order.instCompleteLatticePProd._proof_1 from OmegaChecks.InitPort.Alternatives.InternalOrder by_constructive_rules keeping_private_names
port_definition Lean.Order.instCompleteLatticePProd with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Order.instPartialOrderExceptT with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Order.instMonoBindExceptT by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Order.instPartialOrderOption._aux_1 keeping_private_names with_pinned_visibility
port_proof Lean.Order.instPartialOrderOption._proof_5 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Order.instPartialOrderOption._proof_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Order.instPartialOrderOption._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Order.instPartialOrderOption with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Order.instMonoBindOption by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Order.is_meet_pprod by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Order.monotone_exceptTRun by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Order.monotone_ite from OmegaChecks.InitPort.Alternatives.InternalOrder by_constructive_rules keeping_private_names
port_definition Lean.Order.«term_⊑_» with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Order.«term⊥» with_meta_code keeping_private_names with_pinned_visibility

port_monotonicity_rules

port_proof Lean.Order.instPartialOrderProd._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Order.instPartialOrderProd._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Order.instPartialOrderProd._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Order.instPartialOrderProd with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Order.Prod.is_sup_of_pprod by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Order.Prod.mk_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Order.Prod.mk_le_snd by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Order.instCCPOProd._proof_1 from OmegaChecks.InitPort.Alternatives.InternalOrder by_constructive_rules keeping_private_names
port_definition Lean.Order.instCCPOProd with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Order.instCompleteLatticeProd._proof_1 from OmegaChecks.InitPort.Alternatives.InternalOrder by_constructive_rules keeping_private_names
port_definition Lean.Order.instCompleteLatticeProd with_native_code keeping_private_names with_pinned_visibility

port_direct_simp_rules

port_defeq_tags

port_grind_pattern Lean.Order.PartialOrder.rel_refl

attribute [instance] Omega.Lean.Order.CCPO.toPartialOrder
attribute [instance] Omega.Lean.Order.CompleteLattice.toPartialOrder
attribute [instance] Omega.Lean.Order.instPartialOrderPProd
attribute [instance] Omega.Lean.Order.instCCPOPProd
attribute [instance] Omega.Lean.Order.instCompleteLatticePProd
attribute [instance] Omega.Lean.Order.instPartialOrderProd
attribute [instance] Omega.Lean.Order.instCCPOProd
attribute [instance] Omega.Lean.Order.instCompleteLatticeProd
attribute [instance] Omega.Lean.Order.instPartialOrderUnit
attribute [instance] Omega.Lean.Order.instCCPOUnit
attribute [instance] Omega.Lean.Order.instCompleteLatticeUnit
attribute [instance] Omega.Lean.Order.FlatOrder.instOrder
attribute [instance] Omega.Lean.Order.instPartialOrderOption
attribute [instance] Omega.Lean.Order.instMonoBindOption
attribute [instance] Omega.Lean.Order.instPartialOrderExceptT
attribute [instance] Omega.Lean.Order.instCCPOExceptT
attribute [instance] Omega.Lean.Order.instMonoBindExceptT
