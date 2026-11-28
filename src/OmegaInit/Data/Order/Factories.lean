module
public import Init.Data.Order.Factories
public import OmegaInit.Data.Order.Classes
public import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (LE.ofLT.eq_1)
end Omega
namespace Omega.LE
export _root_.LE (ofLT)
end Omega.LE
namespace Omega.Max
export _root_.Max (leftLeaningOfLE)
end Omega.Max
namespace Omega.Min
export _root_.Min (leftLeaningOfLE)
end Omega.Min
namespace Omega.Std.IsLinearOrder
export _root_.Std.IsLinearOrder (of_le)
end Omega.Std.IsLinearOrder
namespace Omega.Std.IsLinearPreorder
export _root_.Std.IsLinearPreorder (of_le)
end Omega.Std.IsLinearPreorder
namespace Omega.Std.IsPartialOrder
export _root_.Std.IsPartialOrder (of_le)
end Omega.Std.IsPartialOrder
namespace Omega.Std.IsPreorder
export _root_.Std.IsPreorder (of_le)
end Omega.Std.IsPreorder
namespace Omega.Std.LawfulOrderBEq
export _root_.Std.LawfulOrderBEq (of_le)
end Omega.Std.LawfulOrderBEq
namespace Omega.Std.LawfulOrderInf
export _root_.Std.LawfulOrderInf (of_le of_lt)
end Omega.Std.LawfulOrderInf
namespace Omega.Std.LawfulOrderLT
export _root_.Std.LawfulOrderLT (of_le)
end Omega.Std.LawfulOrderLT
namespace Omega.Std.LawfulOrderMax
export _root_.Std.LawfulOrderMax (of_le_max of_lt of_max_le_iff)
end Omega.Std.LawfulOrderMax
namespace Omega.Std.LawfulOrderMin
export _root_.Std.LawfulOrderMin (of_le_min_iff of_lt of_min_le)
end Omega.Std.LawfulOrderMin
namespace Omega.Std.LawfulOrderSup
export _root_.Std.LawfulOrderSup (of_le of_lt)
end Omega.Std.LawfulOrderSup
