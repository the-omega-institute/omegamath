module
public import Init.Data.Order.Lemmas
public import OmegaInit.Data.Order.Classes

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std
export _root_.Std (beq_iff_le_and_ge instAntisymmLeOfIsPartialOrder instAsymmLtOfLawfulOrderLT instIrreflOfAsymm instReflLeOfIsPreorder instReflOfTotal instTotalLeOfIsLinearPreorder instTransLeOfIsPreorder instTransLtOfLeOfLawfulOrderLT le_antisymm le_min_iff le_of_lt le_of_not_ge le_refl le_total le_trans lt_iff_le_and_not_ge lt_irrefl lt_of_le_of_lt lt_of_le_of_ne lt_of_lt_of_le max_eq_ite max_eq_or max_le_iff min_eq_ite min_eq_or ne_of_lt not_le not_le_of_gt)
end Omega.Std
namespace Omega.Std.Total
export _root_.Std.Total (rel_of_not_rel_swap)
end Omega.Std.Total
