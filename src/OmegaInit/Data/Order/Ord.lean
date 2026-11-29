module
public import Init.Data.Order.Ord
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.Ord.Array

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.LawfulBEqOrd.compare_eq_iff_beq Std.LawfulEqOrd.compare_eq_iff_eq Std.LawfulEqOrd.eq_of_compare Std.TransOrd.compareOfLessAndEq_of_antisymm_of_trans_of_total_of_not_le Std.TransOrd.compareOfLessAndEq_of_lt_trans_of_lt_iff Std.TransOrd.isLE_trans)
end Omega
namespace Omega.Array
export _root_.Array (instLawfulBEqCmpCompareLex instLawfulEqCmpCompareLex instOrientedCmpCompareLex instReflCmpCompareLex instTransCmpCompareLex)
end Omega.Array
namespace Omega.List
export _root_.List (instLawfulBEqCmpCompareLex instLawfulEqCmpCompareLex instOrientedCmpCompareLex instReflCmpCompareLex instTransCmpCompareLex)
end Omega.List
namespace Omega.Std
export _root_.Std (LawfulBEqCmp LawfulBEqOrd LawfulEqCmp LawfulEqOrd OrientedCmp OrientedOrd ReflCmp ReflOrd TransCmp TransOrd instLawfulBEqCmpOfLawfulEqCmpOfLawfulBEq instReflCmpOfOrientedCmp)
end Omega.Std
namespace Omega.Std.LawfulBEqCmp
export _root_.Std.LawfulBEqCmp (casesOn compare_eq_iff_beq mk rec recOn)
end Omega.Std.LawfulBEqCmp
namespace Omega.Std.LawfulEqCmp
export _root_.Std.LawfulEqCmp (casesOn compare_eq_iff_eq eq_of_compare mk rec recOn toReflCmp)
end Omega.Std.LawfulEqCmp
namespace Omega.Std.OrientedCmp
export _root_.Std.OrientedCmp (casesOn eq_comm eq_swap eq_symm gt_iff_lt isGE_eq_isLE lt_of_gt lt_of_not_isLE mk not_isLE_of_lt not_lt_of_isLE rec recOn)
end Omega.Std.OrientedCmp
namespace Omega.Std.ReflCmp
export _root_.Std.ReflCmp (casesOn cmp_eq_of_eq compare_self mk rec recOn)
end Omega.Std.ReflCmp
namespace Omega.Std.TransCmp
export _root_.Std.TransCmp (casesOn isLE_trans lt_of_eq_of_lt lt_of_isLE_of_lt lt_of_lt_of_eq lt_of_lt_of_isLE lt_trans mk rec recOn toOrientedCmp)
end Omega.Std.TransCmp
