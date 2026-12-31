module
public import Init.Grind.Ordered.Module
public import OmegaInit.Data.Order.Classes
public import OmegaInit.Grind.Module.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Grind
export _root_.Lean.Grind (ExistsAddOfLT OrderedAdd)
end Omega.Lean.Grind
namespace Omega.Lean.Grind.ExistsAddOfLT
export _root_.Lean.Grind.ExistsAddOfLT (casesOn exists_add_of_le mk rec recOn)
end Omega.Lean.Grind.ExistsAddOfLT
namespace Omega.Lean.Grind.OrderedAdd
export _root_.Lean.Grind.OrderedAdd (add_le_add add_le_left add_le_left_iff add_le_right add_le_right_iff add_lt_add add_lt_left add_lt_left_iff add_lt_right add_lt_right_iff casesOn le_neg_iff lt_neg_iff mk neg_le_iff neg_lt_iff neg_nonneg_iff neg_pos_iff nsmul_le_nsmul nsmul_le_nsmul_of_le_of_le_of_nonneg nsmul_lt_nsmul_iff nsmul_nonneg nsmul_pos_iff rec recOn sub_nonneg_iff sub_pos_iff zsmul_le_zsmul zsmul_le_zsmul_of_le_of_le_of_nonneg_of_nonneg zsmul_lt_zsmul_iff zsmul_neg_iff zsmul_nonneg zsmul_nonpos zsmul_pos_iff)
end Omega.Lean.Grind.OrderedAdd
