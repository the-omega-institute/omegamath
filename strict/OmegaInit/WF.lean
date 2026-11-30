/-
Copyright (c) 2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module
prelude
public import OmegaInit.SizeOf
public import OmegaInit.Core
public import OmegaInit.BinderNameHint
public import OmegaInit.SizeOf
import OmegaInit.SimpLemmas
import OmegaInit.Data.Nat.Basic

noncomputable section

port_inductive Acc
port_inductive WellFounded
port_definition Acc.ndrec
port_definition Acc.ndrecOn
port_proof Acc.inv
port_proof WellFounded.apply
port_definition WellFounded.recursion
port_proof WellFounded.induction
port_definition WellFounded.fixF
port_proof WellFounded.fixF_eq
port_definition WellFounded.fix
port_proof WellFounded.fix_eq
port_well_founded_fix_code
port_native_records WellFoundedRelation
port_private_declaration Nat.lt_wfRel.match_1
port_proof Nat.lt_wfRel._proof_3 by_constructive_casts
port_definition Nat.lt_wfRel with_native_code
port_definition Nat.strongRecOn

public section
namespace Nat
export _root_.Omega.Nat (lt_wfRel strongRecOn)
end Nat

port_definition WellFounded.wrap with_native_code
port_proof WellFounded.val_wrap by_reflexivity

namespace Omega

/-- Mark the value of a parameter during well-founded recursion. -/
@[expose, implicit_reducible] public def wfParam {α : Sort u} (a : α) : α := a

end Omega

port_definition WellFounded.Nat.eager with_native_code
port_proof WellFounded.Nat.fix.go._proof_1
port_proof WellFounded.Nat.fix._proof_1
port_definition WellFounded.Nat.fix.go
port_structural_code WellFounded.Nat.fix.go on_arg 5 using
  fun {α} {motive} h step fuel =>
    Nat.casesOn (motive := fun k => ∀ (x : α), Omega.Nat.lt (h x) k → motive x) fuel
      (fun x impossible => Omega.False.elim (Omega.Nat.not_succ_le_zero (h x) impossible))
      (fun k x bound => step x (fun y smaller =>
        Omega.WellFounded.Nat.fix.go h step k y
          (Omega.Nat.lt_of_lt_of_le smaller (Omega.Nat.le_of_lt_succ bound))))
port_proof WellFounded.Nat.eager_eq
port_proof WellFounded.Nat.fix._proof_2
port_definition WellFounded.Nat.fix with_native_code

/- WellFounded.Nat.fix.go_congr and WellFounded.Nat.fix_eq quantify over all
steps F. With the pinned fuel recursion both imply equality of all dependent
functions on an empty domain (MeasuredRecursion.ofFuelCongruence and
ofFixEquation). For a step preserving pointwise agreement of its smaller
recursive calls, goCongrOfRespectsCalls and fixEqOfRespectsCalls establish the
two conclusions with no axioms. The unrestricted statements remain open. -/

port_proof Subrelation.accessible
port_proof Subrelation.wf
port_proof InvImage.accAux
port_proof InvImage.accessible
port_proof InvImage.wf
port_proof invImage._proof_1
port_definition invImage with_native_code
port_definition measure with_native_code with_pinned_visibility
port_definition sizeOfWFRel with_native_code with_pinned_visibility
attribute [local instance 100] Omega.sizeOfWFRel
port_proof Acc.transGen
port_proof WellFounded.transGen

port_inductive Prod.Lex
port_proof Prod.lexAccessible
port_definition Prod.lex.match_1 with_pinned_visibility
port_proof Prod.lex._proof_1
port_definition Prod.lex with_native_code with_pinned_visibility
port_definition Prod.instWellFoundedRelation with_native_code with_pinned_visibility
attribute [local instance] Omega.Prod.instWellFoundedRelation
port_alternative_proof Prod.lex_def from OmegaChecks.InitPort.Alternatives.Logic

port_proof acc_transGen_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Acc.inv_of_transGen by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Nat.caseStrongRecOn.match_1 keeping_private_names with_pinned_visibility
port_definition Nat.caseStrongRecOn keeping_private_names with_pinned_visibility
port_definition PSigma.lex.match_1 keeping_private_names with_pinned_visibility
port_definition Prod.Lex.instDecidableRelOfDecidableEq.match_3 keeping_private_names with_pinned_visibility
port_proof Prod.Lex.instDecidableRelOfDecidableEq._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Prod.Lex.instDecidableRelOfDecidableEq._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Prod.Lex.instDecidableRelOfDecidableEq.match_1 keeping_private_names with_pinned_visibility
port_definition Prod.Lex.instDecidableRelOfDecidableEq.match_5 keeping_private_names with_pinned_visibility
port_proof Prod.Lex.instDecidableRelOfDecidableEq._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Prod.Lex.instDecidableRelOfDecidableEq with_native_code keeping_private_names with_pinned_visibility
port_proof Prod.Lex.right' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof WellFounded.Nat.fix.go.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_definition WellFoundedRelation.ctorIdx keeping_private_names with_pinned_visibility
port_definition WellFoundedRelation.noConfusionType keeping_private_names with_pinned_visibility
port_definition WellFoundedRelation.noConfusion keeping_private_names with_pinned_visibility
port_definition WellFoundedRelation.mk.noConfusion keeping_private_names with_pinned_visibility

port_proof emptyWf._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition emptyWf with_native_code keeping_private_names with_pinned_visibility
port_proof ite_eq_dite by_constructive_rules keeping_private_names with_pinned_visibility
port_inductive Acc.below
port_proof Acc.brecOn by_constructive_rules keeping_private_names with_pinned_visibility
port_inductive PSigma.Lex
port_inductive PSigma.RevLex
port_definition PSigma.SkipLeft keeping_private_names with_pinned_visibility
port_proof PSigma.lexAccessible by_constructive_rules keeping_private_names with_pinned_visibility
port_proof PSigma.lex._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition PSigma.lex with_native_code keeping_private_names with_pinned_visibility
port_definition PSigma.instWellFoundedRelation with_native_code keeping_private_names with_pinned_visibility
port_definition PSigma.lexNdep keeping_private_names with_pinned_visibility
port_private_declaration PSigma.lexNdepWf.match_1_1 by_constructive_rules keeping_private_names
port_proof PSigma.lexNdepWf by_constructive_rules keeping_private_names with_pinned_visibility
port_proof PSigma.mkSkipLeft by_constructive_rules keeping_private_names with_pinned_visibility
port_proof PSigma.revLexAccessible by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration PSigma.revLex.match_1_1 by_constructive_rules keeping_private_names
port_proof PSigma.revLex by_constructive_rules keeping_private_names with_pinned_visibility
port_proof PSigma.skipLeft._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition PSigma.skipLeft with_native_code keeping_private_names with_pinned_visibility
port_inductive Prod.RProd
port_proof Prod.RProdSubLex by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Prod.rprod._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Prod.rprod with_native_code keeping_private_names with_pinned_visibility

attribute [instance 100] Omega.sizeOfWFRel
attribute [instance] Omega.Prod.Lex.instDecidableRelOfDecidableEq
attribute [instance] Omega.Prod.instWellFoundedRelation
attribute [instance] Omega.PSigma.instWellFoundedRelation

port_direct_simp_rules

port_defeq_tags

port_grind_pattern Prod.lex_def

namespace Nat
export _root_.Omega.Nat (caseStrongRecOn)
end Nat
