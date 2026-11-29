module
public import Init.Grind.Ordered.Ring
public import OmegaInit.Grind.Ordered.Module
public import OmegaInit.Grind.Ring.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (OfNat.ofNat.eq_1)
end Omega
namespace Omega.Lean.Grind
export _root_.Lean.Grind (OrderedRing)
end Omega.Lean.Grind
namespace Omega.Lean.Grind.OrderedRing
export _root_.Lean.Grind.OrderedRing (casesOn instIsCharPOfNatNatOfLawfulOrderLT le_of_intCast_le_intCast le_of_natCast_le_natCast lt_of_intCast_lt_intCast lt_of_natCast_lt_natCast mk mul_lt_mul_of_neg_left mul_lt_mul_of_neg_right mul_lt_mul_of_pos_left mul_lt_mul_of_pos_right mul_neg_of_neg_of_pos mul_neg_of_pos_of_neg mul_pos mul_pos_iff mul_pos_of_neg_of_neg natCast_le_natCast_of_le natCast_lt_natCast_of_lt natCast_nonneg neg_intCast_of_neg neg_one_lt_zero nonneg_intCast_of_nonneg nonpos_intCast_of_nonpos not_one_lt_zero ofNat_nonneg pos_intCast_of_pos pos_natCast_of_pos rec recOn sq_pos toOrderedAdd zero_le_one zero_lt_one)
end Omega.Lean.Grind.OrderedRing
