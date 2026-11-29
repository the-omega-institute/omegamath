module
public import Init.Data.Order.Ord
public import OmegaInit.Data.Ord.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.LawfulBEqOrd.compare_eq_iff_beq Std.LawfulEqOrd.compare_eq_iff_eq Std.LawfulEqOrd.eq_of_compare Std.TransOrd.isLE_trans)
end Omega
namespace Omega.Std
export _root_.Std (LawfulBEqCmp LawfulBEqOrd LawfulEqCmp LawfulEqOrd OrientedCmp OrientedOrd ReflCmp TransCmp TransOrd)
end Omega.Std
namespace Omega.Std.LawfulBEqCmp
export _root_.Std.LawfulBEqCmp (casesOn compare_eq_iff_beq mk rec recOn)
end Omega.Std.LawfulBEqCmp
namespace Omega.Std.LawfulEqCmp
export _root_.Std.LawfulEqCmp (casesOn compare_eq_iff_eq eq_of_compare mk rec recOn toReflCmp)
end Omega.Std.LawfulEqCmp
namespace Omega.Std.OrientedCmp
export _root_.Std.OrientedCmp (casesOn eq_swap isGE_eq_isLE mk rec recOn)
end Omega.Std.OrientedCmp
namespace Omega.Std.ReflCmp
export _root_.Std.ReflCmp (casesOn cmp_eq_of_eq compare_self mk rec recOn)
end Omega.Std.ReflCmp
namespace Omega.Std.TransCmp
export _root_.Std.TransCmp (casesOn isLE_trans mk rec recOn toOrientedCmp)
end Omega.Std.TransCmp
