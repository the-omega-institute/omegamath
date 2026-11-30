module
public import Init.Grind.FieldNormNum
public import OmegaInit.Data.Rat.Basic
public import OmegaInit.Grind.Ring.Field

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Grind.Field.NormNum.ofRat.eq_1)
end Omega
namespace Omega.Lean.Grind.Field.NormNum
export _root_.Lean.Grind.Field.NormNum (add_eq div_eq eq_int eq_inv eq_mul_inv intCast_eq mul_eq natCast_eq neg_eq npow_eq ofNat_eq ofRat ofRat_add ofRat_add' ofRat_div ofRat_mul ofRat_mul' ofRat_neg ofRat_npow ofRat_npow' ofRat_sub ofRat_sub' ofRat_zpow sub_eq zpow_eq)
end Omega.Lean.Grind.Field.NormNum
