module
public import Init.Data.Order.Ord
public import OmegaInit.Data.Ord.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.LawfulEqOrd.compare_eq_iff_eq)
end Omega
namespace Omega.Std
export _root_.Std (LawfulEqCmp LawfulEqOrd OrientedCmp OrientedOrd ReflCmp)
end Omega.Std
namespace Omega.Std.LawfulEqCmp
export _root_.Std.LawfulEqCmp (casesOn compare_eq_iff_eq eq_of_compare mk rec recOn toReflCmp)
end Omega.Std.LawfulEqCmp
namespace Omega.Std.OrientedCmp
export _root_.Std.OrientedCmp (casesOn eq_swap isGE_eq_isLE mk rec recOn)
end Omega.Std.OrientedCmp
namespace Omega.Std.ReflCmp
export _root_.Std.ReflCmp (casesOn cmp_eq_of_eq compare_self mk rec recOn)
end Omega.Std.ReflCmp
