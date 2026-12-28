/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
import OmegaInit.BinderNameHint
public import OmegaInit.Core

@[expose] public section

port_native_records Alternative, ToBool, ForM
namespace Omega
export ForM (forM)
end Omega

port_definition instForInOfForIn' with_native_code
attribute [local instance 500] Omega.instForInOfForIn'
port_definition Functor.mapRev with_native_code
port_definition Functor.discard with_native_code
port_definition instOrElseOfAlternative with_native_code
port_definition Bind.kleisliLeft with_native_code
port_definition Bind.kleisliRight with_native_code
port_definition Bind.bindLeft with_native_code
port_definition ForInStep.value.match_1 with_native_code
port_definition ForInStep.value with_native_code
port_definition optional with_native_code
port_definition guard with_native_code
port_definition instToBoolBool with_native_code

port_native_records MonadControl, MonadControlT
port_definition instMonadControlTOfPure with_native_code
port_definition instMonadControlTOfMonadControl with_native_code
port_definition controlAt with_native_code
port_definition control with_native_code

/- Open: forIn'_eq_forIn compares the results of looping with and without an
explicit membership witness. funextFromForInEq specializes the unrestricted
loop operation to obtain dependent function extensionality. -/

port_definition bool.match_1 keeping_private_names with_pinned_visibility
port_definition andM keeping_private_names with_pinned_visibility
port_definition orM keeping_private_names with_pinned_visibility

port_definition «term_<&&>_» with_meta_code keeping_private_names with_pinned_visibility
port_definition «term_<&>_» with_meta_code keeping_private_names with_pinned_visibility
port_definition «term_<=<_» with_meta_code keeping_private_names with_pinned_visibility
port_definition «term_<||>_» with_meta_code keeping_private_names with_pinned_visibility
port_definition «term_=<<_» with_meta_code keeping_private_names with_pinned_visibility
port_definition «term_>=>_» with_meta_code keeping_private_names with_pinned_visibility
port_control_syntax

recommended_spelling "mapRev" for "<&>" in [Omega.Functor.mapRev, Omega.«term_<&>_»]
recommended_spelling "orM" for "<||>" in [Omega.orM, Omega.«term_<||>_»]
recommended_spelling "andM" for "<&&>" in [Omega.andM, Omega.«term_<&&>_»]
recommended_spelling "kleisliRight" for ">=>" in [Omega.Bind.kleisliRight, Omega.«term_>=>_»]
recommended_spelling "kleisliLeft" for "<=<" in [Omega.Bind.kleisliLeft, Omega.«term_<=<_»]
recommended_spelling "bindLeft" for "=<<" in [Omega.Bind.bindLeft, Omega.«term_=<<_»]

port_proof forIn_eq_forIn' by_constructive_rules with_pinned_visibility
attribute [wf_preprocess] Omega.forIn_eq_forIn'

port_definition Alternative.ctorIdx keeping_private_names with_pinned_visibility
port_definition Alternative.noConfusionType keeping_private_names with_pinned_visibility
port_definition Alternative.noConfusion keeping_private_names with_pinned_visibility
port_definition Alternative.mk.noConfusion keeping_private_names with_pinned_visibility
port_proof ForInStep.value_done by_constructive_rules keeping_private_names with_pinned_visibility
port_proof ForInStep.value_yield by_constructive_rules keeping_private_names with_pinned_visibility
port_definition ForM.ctorIdx keeping_private_names with_pinned_visibility
port_definition ForM.noConfusionType keeping_private_names with_pinned_visibility
port_definition ForM.noConfusion keeping_private_names with_pinned_visibility
port_definition ForM.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadControl.ctorIdx keeping_private_names with_pinned_visibility
port_definition MonadControl.noConfusionType keeping_private_names with_pinned_visibility
port_definition MonadControl.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadControl.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadControlT.ctorIdx keeping_private_names with_pinned_visibility
port_definition MonadControlT.noConfusionType keeping_private_names with_pinned_visibility
port_definition MonadControlT.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadControlT.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition ToBool.ctorIdx keeping_private_names with_pinned_visibility
port_definition ToBool.noConfusionType keeping_private_names with_pinned_visibility
port_definition ToBool.noConfusion keeping_private_names with_pinned_visibility
port_definition ToBool.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition bool keeping_private_names with_pinned_visibility
port_definition notM keeping_private_names with_pinned_visibility

attribute [instance 500] Omega.instForInOfForIn'
attribute [instance] Omega.Alternative.toApplicative
attribute [instance] Omega.instOrElseOfAlternative
attribute [instance] Omega.instToBoolBool
attribute [instance] Omega.instMonadControlTOfMonadControl
attribute [instance] Omega.instMonadControlTOfPure
attribute [default_instance] Omega.instForInOfForIn'

port_direct_simp_rules

port_defeq_tags
