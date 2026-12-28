module
public import Init.Omega.Constraint
public import OmegaInit.Data.ToString.Basic
public import OmegaInit.Omega.Coeffs

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Omega.Constraint.add.eq_1 Lean.Omega.Constraint.combine.eq_1 Lean.Omega.Constraint.div.eq_1 Lean.Omega.Constraint.exact.eq_1 Lean.Omega.Constraint.flip.eq_1 Lean.Omega.Constraint.isImpossible.eq_1 Lean.Omega.Constraint.isImpossible.eq_2 Lean.Omega.Constraint.isImpossible.match_1 Lean.Omega.Constraint.map.eq_1 Lean.Omega.Constraint.mk.inj Lean.Omega.Constraint.mk.noConfusion Lean.Omega.Constraint.mk.sizeOf_spec Lean.Omega.Constraint.neg.eq_1 Lean.Omega.Constraint.sat'.eq_1 Lean.Omega.Constraint.sat.eq_1 Lean.Omega.Constraint.scale.eq_1 Lean.Omega.Constraint.translate.eq_1 Lean.Omega.Constraint.trivial.eq_1 Lean.Omega.LowerBound.sat Lean.Omega.UpperBound.sat Lean.Omega.bmod_coeffs.eq_1 Lean.Omega.instBEqConstraint.beq Lean.Omega.instBEqConstraint.beq.match_1 Lean.Omega.instDecidableEqConstraint.decEq Lean.Omega.instDecidableEqConstraint.decEq.match_1 Lean.Omega.instReprConstraint.repr Lean.Omega.normalize.eq_1 Lean.Omega.normalize?.match_1 Lean.Omega.positivize.eq_1 Lean.Omega.tidy?.match_1 Option.merge.eq_1 Option.merge.eq_2 Option.merge.eq_3 Option.merge.eq_4)
end Omega
namespace Omega.Lean.Omega
export _root_.Lean.Omega (Constraint LowerBound UpperBound bmod_coeffs bmod_div_term bmod_sat combo_sat' instBEqConstraint instDecidableEqConstraint instReprConstraint normalize normalize? normalize?_eq_some normalizeCoeffs normalizeConstraint normalize_sat positivize positivize? positivize?_eq_some positivizeCoeffs positivizeConstraint positivize_sat tidy tidy? tidyCoeffs tidyConstraint tidy_sat)
end Omega.Lean.Omega
namespace Omega.Lean.Omega.Constraint
export _root_.Lean.Omega.Constraint (add addEquality_sat addInequality_sat add_sat casesOn combine combine_sat' combo combo_sat ctorIdx div div_sat div_sat' exact exact_sat flip impossible instToString isExact isImpossible lowerBound map mk neg neg_sat noConfusion noConfusionType not_sat'_of_isImpossible not_sat_of_isImpossible rec recOn sat sat' scale scale_sat translate translate_sat trivial trivial_say upperBound)
end Omega.Lean.Omega.Constraint
