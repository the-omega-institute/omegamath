module
public import Init.Data.Order.Lemmas
public import OmegaInit.Data.Order.Classes

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std
export _root_.Std (instAntisymmLeOfIsPartialOrder instIrreflOfAsymm instReflLeOfIsPreorder instTotalLeOfIsLinearPreorder instTransLeOfIsPreorder instTransLtOfLeOfLawfulOrderLT le_antisymm le_min_iff le_refl le_total le_trans lt_iff_le_and_not_ge lt_of_le_of_ne max_eq_or max_le_iff min_eq_or)
end Omega.Std
