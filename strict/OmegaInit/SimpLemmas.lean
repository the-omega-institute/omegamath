/-
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura

notation, basic datatypes and type classes
-/
module
prelude
public import OmegaInit.Core

namespace Omega

public theorem iff_congr {p₁ p₂ q₁ q₂ : Prop} (h₁ : Iff p₁ p₂) (h₂ : Iff q₁ q₂) :
    Iff (Iff p₁ q₁) (Iff p₂ q₂) :=
  Iff.intro (fun h => h₁.symm.trans (h.trans h₂))
    (fun h => h₁.trans (h.trans h₂.symm))

public theorem and_self_left {a b : Prop} : Iff (And a (And a b)) (And a b) :=
  Iff.intro And.right (fun h => And.intro h.left h)

public theorem and_self_right {a b : Prop} : Iff (And (And a b) b) (And a b) :=
  Iff.intro And.left (fun h => And.intro h h.right)

public theorem or_self_left {a b : Prop} : Iff (Or a (Or a b)) (Or a b) :=
  Iff.intro (fun h => Or.elim h Or.inl (fun x => x)) Or.inr

public theorem or_self_right {a b : Prop} : Iff (Or (Or a b) b) (Or a b) :=
  Iff.intro (fun h => Or.elim h (fun x => x) Or.inr) Or.inl

end Omega

port_proof and_assoc
port_proof and_congr_right
port_proof and_congr_left
port_proof and_iff_left_of_imp
port_proof and_iff_left_iff_imp
port_proof and_iff_right_of_imp
port_proof and_iff_right_iff_imp
port_proof and_imp
port_proof and_not_self
port_proof forall_prop_congr_dom
port_proof of_eq_true
port_proof have_body_congr'
port_proof have_body_congr_dep'
port_proof have_unused' by_reflexivity
port_proof have_unused_dep'
port_proof have_val_congr'
port_proof or_iff_left_of_imp
port_proof or_iff_left_iff_imp
port_proof implies_congr
port_proof implies_congr_left
port_proof implies_congr_right
port_proof let_val_congr
port_proof ne_eq by_reflexivity
port_proof not_and
port_proof not_and_self
port_proof not_iff_self
port_proof of_eq_false
port_proof Or.imp
port_proof Or.imp_right
port_proof Or.imp_left
port_proof or_assoc
port_proof or_iff_right_of_imp
port_proof Bool.false_and by_reflexivity
port_proof Bool.false_or by_reflexivity
port_proof Bool.not_false by_reflexivity
port_proof Bool.not_true by_reflexivity
port_proof Bool.true_and by_reflexivity
port_proof Bool.true_or by_reflexivity
port_proof Eq.mpr_not
port_proof Eq.mpr_prop

public section
namespace Bool
export _root_.Omega.Bool (false_and false_or not_false not_true true_and true_or)
end Bool
namespace Eq
export _root_.Omega.Eq (mpr_not mpr_prop)
end Eq

port_proof ite_self

port_proof dite_congr

port_private_declaration or_false.match_1_1
port_private_declaration false_or.match_1_1

port_proof Bool.and_false by_constructive_casts

namespace Bool
export _root_.Omega.Bool (and_false)
end Bool

port_proof ite_congr by_constructive_casts

port_proof Bool.and_self by_constructive_casts
port_proof Bool.and_true by_constructive_casts

port_proof beq_self_eq_true by_constructive_casts

namespace Bool
export _root_.Omega.Bool (and_self and_true)
end Bool

port_proof Decidable.decide.congr_simp by_constructive_casts

namespace Omega.Decidable.decide
export _root_.Decidable.decide (congr_simp)
end Omega.Decidable.decide

port_proof Bool.and_assoc by_finite_cases
port_proof Bool.or_assoc by_finite_cases
port_proof Bool.or_false by_finite_cases
port_proof Bool.or_self by_finite_cases
port_proof Bool.or_true by_finite_cases
port_proof decide_eq_false_iff_not by_constructive_casts
namespace Bool
export _root_.Omega.Bool (and_assoc or_assoc or_false or_self or_true)
end Bool

port_proof beq_eq_false_iff_ne by_constructive_rules

/- The pinned simp rewrite uses beq_eq_false_iff_ne._simp_1, a proposition
   equality proved with propext. Its constructive iff is available above. -/

namespace Omega

private theorem andCongrRightIff {a b c : Prop} :
    Iff (Iff (And a b) (And a c)) (a → Iff b c) :=
  Iff.intro
    (fun equivalence ha => Iff.intro (fun hb => (equivalence.mp (And.intro ha hb)).right)
      (fun hc => (equivalence.mpr (And.intro ha hc)).right))
    (fun change => Iff.intro (fun h => And.intro h.left ((change h.left).mp h.right))
      (fun h => And.intro h.left ((change h.left).mpr h.right)))

private theorem andCongrLeftIff {a c b : Prop} :
    Iff (Iff (And a c) (And b c)) (c → Iff a b) :=
  Iff.intro
    (fun equivalence hc => Iff.intro (fun ha => (equivalence.mp (And.intro ha hc)).left)
      (fun hb => (equivalence.mpr (And.intro hb hc)).left))
    (fun change => Iff.intro (fun h => And.intro ((change h.right).mp h.left) h.right)
      (fun h => And.intro ((change h.right).mpr h.left) h.right))

end Omega

port_proof and_congr_right_iff using Omega.andCongrRightIff
port_proof and_congr_left_iff using Omega.andCongrLeftIff

port_proof ite_true by_constructive_casts
port_proof ite_false by_constructive_casts
port_proof dite_true by_constructive_casts
port_proof dite_false by_constructive_casts

port_proof iff_self_and by_constructive_rules with_pinned_visibility
port_proof iff_and_self by_constructive_rules with_pinned_visibility

port_private_declaration or_self.match_1_1 by_constructive_rules keeping_private_names
port_proof bne.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof bne_eq_false_iff_eq by_constructive_rules keeping_private_names with_pinned_visibility

port_proof or_iff_right_iff_imp by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Bool.not_eq_eq_eq_not by_constructive_rules keeping_private_names with_pinned_visibility

private theorem Omega.iteRightOfEqFalse {α : Sort u} {c : Prop} {decision : Omega.Decidable c}
    (a b : α) (h : Omega.Eq c Omega.False) : Omega.Eq (@Omega.ite α c decision a b) b :=
  Omega.ite_eq_right (Omega.of_eq_false h)

port_proof ite_eq_right_of_eq_false using Omega.iteRightOfEqFalse

namespace Bool
export _root_.Omega.Bool (not_eq_eq_eq_not)
end Bool

/- Open original interfaces in Init.SimpLemmas.

and_false, false_and, and_self, and_true, true_and, false_or, or_false, or_self,
or_true, true_or, false_iff, iff_false, iff_self, iff_true, true_iff, false_implies,
true_implies, implies_true, not_false_eq_true and not_true_eq_false equate a
compound proposition with its simplification. instAssociativeAnd, instAssociativeOr,
instIdempotentOpAnd, instIdempotentOpOr, instLawfulIdentityAndTrue and
instLawfulIdentityOrFalse require equalities of propositions in their fields.
Together, and_self, eq_true and the two contextual conjunction equality rules
in Init.PropLemmas are equivalent to propext by conjunctionRulesIffPropext.

forall_congr is pi_congr specialized to proposition fibers. At a proposition
domain, forall_congr and forall_prop_domain_congr imply one another. The latter
implies implies_dep_congr_ctx, which implies implies_congr_ctx. Each contextual
rule identifies the corresponding universally quantified families over False.
When the antecedent is inhabited the dependent contextual rule is constructive.
forall_false is equivalent to the dependent empty-domain equalities together
with (¬ False) = True. false_implies has the same characterization for constant
families. See ArrowNormalization in
OmegaChecks.InitInventory.EqualityNormalization.

ArrowNormalization also proves the full Lean.true_arrow, Lean.true_arrow_congr,
Lean.true_arrow_congr_left and Lean.true_arrow_congr_right types equivalent to
true_implies. Lean.false_arrow and Lean.false_arrow_congr are equivalent to
false_implies. Lean.arrow_true and Lean.arrow_true_congr are equivalent to
implies_true at every domain universe.

eq_true and eq_true_of_decide identify inhabited propositions with True. eq_false,
eq_false' and eq_false_of_decide identify refuted propositions with False. The
premises for their decision variants can use the decision built from the given
proof or refutation. decide_eq_true_eq implies extensionality for decidable
propositions. eq_self at the Boolean value true requires (true = true) = True.
heq_eq_eq equates heterogeneous and homogeneous identity propositions.

not_decide_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_beq_to_not_eq,
Bool.not_eq_true and Bool.not_eq_false equate propositions about Boolean tests.
For Bool.beq_to_eq, Bool.not_eq_true' and Bool.not_eq_false', case analysis on the
Boolean inputs reduces each entire rule to the two equalities in BooleanReflection.Mirror.
Nat.le_zero_eq identifies the proposition a ≤ 0 with a = 0 for every natural a. -/

port_proof bne_self_eq_false by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof bne_iff_ne from OmegaChecks.InitPort.Alternatives.GrindNatModule
port_alternative_proof decide_not from OmegaChecks.InitPort.Alternatives.GrindNatModule

port_proof Bool.not_not by_constructive_rules keeping_private_names with_pinned_visibility

namespace Bool
export _root_.Omega.Bool (not_not)
end Bool

namespace Omega
private theorem boolNotEqNot {a b : Bool} : Iff (Not (Eq a (Bool.not b))) (Eq a b) :=
  Bool.rec (motive := fun a => ∀ b, Iff (Not (Eq a (Bool.not b))) (Eq a b))
    (fun b => Bool.rec (motive := fun b => Iff (Not (Eq Bool.false (Bool.not b))) (Eq Bool.false b))
      (Iff.intro (fun _ => rfl) (fun _ => Bool.ne_true_of_eq_false rfl))
      (Iff.intro (fun h => False.elim (h rfl)) (fun h => False.elim (Bool.ne_true_of_eq_false rfl h))) b)
    (fun b => Bool.rec (motive := fun b => Iff (Not (Eq Bool.true (Bool.not b))) (Eq Bool.true b))
      (Iff.intro (fun h => False.elim (h rfl)) (fun h => False.elim (Bool.ne_false_of_eq_true rfl h)))
      (Iff.intro (fun _ => rfl) (fun _ => Bool.ne_false_of_eq_true rfl)) b) a b
end Omega
port_proof Bool.not_eq_not using Omega.boolNotEqNot
port_proof Bool.not_not_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Arrow keeping_private_names with_pinned_visibility
port_proof Lean.arrow_congr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.arrow_congr_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.arrow_congr_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof beq_false by_constructive_rules keeping_private_names with_pinned_visibility
port_proof beq_self_eq_true' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof beq_true by_constructive_rules keeping_private_names with_pinned_visibility
port_proof bne_self_eq_false' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof dite_cond_congr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof dite_eq_right_of_eq_false by_constructive_rules keeping_private_names with_pinned_visibility
port_proof dite_cond_eq_false by_constructive_rules keeping_private_names with_pinned_visibility
port_proof dite_eq_left_of_eq_true by_constructive_rules keeping_private_names with_pinned_visibility
port_proof dite_cond_eq_true by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof let_congr from OmegaChecks.InitPort.Alternatives.Logic by_constructive_rules keeping_private_names
port_alternative_proof have_congr' from OmegaChecks.InitPort.Alternatives.Logic by_constructive_rules keeping_private_names
port_proof iff_or_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof iff_self_or by_constructive_rules keeping_private_names with_pinned_visibility
port_proof instAssociativeBoolAnd by_constructive_rules keeping_private_names with_pinned_visibility
port_proof instAssociativeBoolOr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof instIdempotentOpBoolAnd by_constructive_rules keeping_private_names with_pinned_visibility
port_proof instIdempotentOpBoolOr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof instLawfulIdentityBoolAndTrue by_constructive_rules keeping_private_names with_pinned_visibility
port_proof instLawfulIdentityBoolOrFalse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof ite_cond_congr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof ite_cond_eq_false by_constructive_rules keeping_private_names with_pinned_visibility
port_proof ite_eq_left_of_eq_true by_constructive_rules keeping_private_names with_pinned_visibility
port_proof ite_cond_eq_true by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof let_body_congr from OmegaChecks.InitPort.Alternatives.Logic by_constructive_rules keeping_private_names

attribute [instance] Omega.instLawfulIdentityBoolOrFalse
attribute [instance] Omega.instIdempotentOpBoolOr
attribute [instance] Omega.instLawfulIdentityBoolAndTrue
attribute [instance] Omega.instIdempotentOpBoolAnd
attribute [instance] Omega.instAssociativeBoolAnd
attribute [instance] Omega.instAssociativeBoolOr

port_direct_simp_rules

port_defeq_tags

namespace Bool
export _root_.Omega.Bool (not_eq_not not_not_eq)
end Bool
