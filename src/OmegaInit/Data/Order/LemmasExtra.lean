module
public import Init.Data.Order.LemmasExtra
public import OmegaInit.Data.Order.Classes
public import OmegaInit.Data.Order.ClassesExtra
public import OmegaInit.Data.Order.Ord

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std
export _root_.Std (compare_eq_eq_iff_eq instAntisymmLeOfLawfulOrderOrdOfLawfulEqOrd instLawfulBEqOrdOfLawfulOrderOrdOfLawfulOrderBEq instLawfulEqOrdOfLawfulOrderOrdOfAntisymmLe instLawfulEqOrdOfLawfulOrderOrdOfIsPartialOrder instLawfulOrderBEqOfLawfulBEqOrdOfLawfulOrderOrd instOrientedOrdOfLawfulOrderOrd instTotalLeOfLawfulOrderOrd instTransOrdOfLawfulOrderOrdOfIsPreorder max_eq_if_isGE_compare max_eq_ite_isGE_compare min_eq_if_isLE_compare min_eq_ite_isLE_compare)
end Omega.Std
namespace Omega.Std.IsLinearOrder
export _root_.Std.IsLinearOrder (of_ord)
end Omega.Std.IsLinearOrder
namespace Omega.Std.IsLinearPreorder
export _root_.Std.IsLinearPreorder (of_ord)
end Omega.Std.IsLinearPreorder
namespace Omega.Std.LawfulOrderBEq
export _root_.Std.LawfulOrderBEq (of_ord)
end Omega.Std.LawfulOrderBEq
namespace Omega.Std.LawfulOrderInf
export _root_.Std.LawfulOrderInf (of_ord)
end Omega.Std.LawfulOrderInf
namespace Omega.Std.LawfulOrderLT
export _root_.Std.LawfulOrderLT (of_ord)
end Omega.Std.LawfulOrderLT
namespace Omega.Std.LawfulOrderMax
export _root_.Std.LawfulOrderMax (of_ord)
end Omega.Std.LawfulOrderMax
namespace Omega.Std.LawfulOrderMin
export _root_.Std.LawfulOrderMin (of_ord)
end Omega.Std.LawfulOrderMin
namespace Omega.Std.LawfulOrderSup
export _root_.Std.LawfulOrderSup (of_ord)
end Omega.Std.LawfulOrderSup
