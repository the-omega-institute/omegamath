module
public import Init.SimpLemmas
public import OmegaInit.Core

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Decidable.decide.congr_simp and_assoc and_congr_left and_congr_left_iff and_congr_right and_congr_right_iff and_iff_left_iff_imp and_iff_left_of_imp and_iff_right_iff_imp and_iff_right_of_imp and_imp and_not_self and_self_left and_self_right beq_eq_false_iff_ne beq_false beq_self_eq_true beq_self_eq_true' beq_true bne.eq_1 bne_eq_false_iff_eq bne_iff_ne bne_self_eq_false bne_self_eq_false' decide_eq_false_iff_not decide_not dite_cond_congr dite_cond_eq_false dite_cond_eq_true dite_congr dite_eq_left_of_eq_true dite_eq_right_of_eq_false dite_false dite_true forall_prop_congr_dom have_body_congr' have_body_congr_dep' have_congr' have_unused' have_unused_dep' have_val_congr' iff_and_self iff_congr iff_or_self iff_self_and iff_self_or implies_congr implies_congr_left implies_congr_right instAssociativeBoolAnd instAssociativeBoolOr instIdempotentOpBoolAnd instIdempotentOpBoolOr instLawfulIdentityBoolAndTrue instLawfulIdentityBoolOrFalse ite_cond_congr ite_cond_eq_false ite_cond_eq_true ite_congr ite_eq_left_of_eq_true ite_eq_right_of_eq_false ite_false ite_self ite_true let_body_congr let_congr let_val_congr ne_eq not_and not_and_self not_iff_self of_eq_false of_eq_true or_assoc or_iff_left_iff_imp or_iff_left_of_imp or_iff_right_iff_imp or_iff_right_of_imp or_self_left or_self_right)
end Omega
namespace Omega.Bool
export _root_.Bool (and_assoc and_false and_self and_true false_and false_or not_eq_eq_eq_not not_eq_not not_false not_not not_not_eq not_true or_assoc or_false or_self or_true true_and true_or)
end Omega.Bool
namespace Omega.Eq
export _root_.Eq (mpr_not mpr_prop)
end Omega.Eq
namespace Omega.Lean
export _root_.Lean (Arrow arrow_congr arrow_congr_left arrow_congr_right)
end Omega.Lean
namespace Omega.Or
export _root_.Or (imp imp_left imp_right)
end Omega.Or
