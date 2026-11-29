module
public import Init.Omega.LinearCombo
public import OmegaInit.Data.ToString.Basic
public import OmegaInit.Omega.Coeffs

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Omega.LinearCombo.coordinate.eq_1 Lean.Omega.LinearCombo.eval.eq_1 Lean.Omega.LinearCombo.mk.inj Lean.Omega.LinearCombo.mk.noConfusion Lean.Omega.LinearCombo.mk.sizeOf_spec Lean.Omega.LinearCombo.mul.eq_1 Lean.Omega.instDecidableEqLinearCombo.decEq Lean.Omega.instDecidableEqLinearCombo.decEq.match_1 Lean.Omega.instReprLinearCombo.repr)
end Omega
namespace Omega.Lean.Omega
export _root_.Lean.Omega (LinearCombo instDecidableEqLinearCombo instReprLinearCombo)
end Omega.Lean.Omega
namespace Omega.Lean.Omega.LinearCombo
export _root_.Lean.Omega.LinearCombo (add add_coeffs add_const add_eval casesOn coeffs const coordinate coordinate_eval coordinate_eval_0 coordinate_eval_1 coordinate_eval_2 coordinate_eval_3 coordinate_eval_4 coordinate_eval_5 coordinate_eval_6 coordinate_eval_7 coordinate_eval_8 coordinate_eval_9 ctorIdx eval eval_nil ext instAdd instHMulInt instInhabited instNeg instSub instToString isAtom mk mul mul_eval mul_eval_of_const_left mul_eval_of_const_right neg neg_coeffs neg_const neg_eval noConfusion noConfusionType rec recOn smul smul_coeffs smul_const smul_eval smul_eval_comm sub sub_coeffs sub_const sub_eq_add_neg sub_eval)
end Omega.Lean.Omega.LinearCombo
