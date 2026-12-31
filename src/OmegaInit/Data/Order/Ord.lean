module
public import Init.Data.Order.Ord
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.BEq
public import OmegaInit.Data.Ord.Array

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.LawfulBEqOrd.compare_beq_eq_beq Std.LawfulBEqOrd.compare_eq_iff_beq Std.LawfulBEqOrd.equivBEq Std.LawfulBEqOrd.isEq_compare_eq_beq Std.LawfulBEqOrd.lawfulBEq Std.LawfulBEqOrd.lawfulEqOrd Std.LawfulBEqOrd.not_compare_eq_iff_beq_eq_false Std.LawfulBEqOrd.opposite Std.LawfulEqOrd.compare_beq_iff_eq Std.LawfulEqOrd.compare_eq_iff_eq Std.LawfulEqOrd.eq_of_compare Std.LawfulEqOrd.opposite Std.OrientedOrd.eq_swap Std.OrientedOrd.opposite Std.ReflOrd.compare_self Std.ReflOrd.isLE_rfl Std.TransOrd.compareOfLessAndEq_of_antisymm_of_trans_of_total_of_not_le Std.TransOrd.compareOfLessAndEq_of_lt_trans_of_lt_iff Std.TransOrd.isGE_trans Std.TransOrd.isLE_trans Std.TransOrd.opposite compareOn.eq_1)
end Omega
namespace Omega.Array
export _root_.Array (instLawfulBEqCmpCompareLex instLawfulBEqOrd instLawfulEqCmpCompareLex instLawfulEqOrd instOrientedCmpCompareLex instOrientedOrd instReflCmpCompareLex instReflOrd instTransCmpCompareLex instTransOrd)
end Omega.Array
namespace Omega.Bool
export _root_.Bool (instLawfulEqOrd instTransOrd)
end Omega.Bool
namespace Omega.Fin
export _root_.Fin (instLawfulEqOrd instOrientedOrd instTransOrd)
end Omega.Fin
namespace Omega.Int
export _root_.Int (instLawfulEqOrd instTransOrd)
end Omega.Int
namespace Omega.List
export _root_.List (instLawfulBEqCmpCompareLex instLawfulBEqOrd instLawfulEqCmpCompareLex instLawfulEqOrd instOrientedCmpCompareLex instOrientedOrd instReflCmpCompareLex instReflOrd instTransCmpCompareLex instTransOrd)
end Omega.List
namespace Omega.Nat
export _root_.Nat (instLawfulEqOrd instTransOrd)
end Omega.Nat
namespace Omega.Option
export _root_.Option (instLawfulBEqOrd instLawfulEqOrd instOrientedOrd instReflOrd instTransOrd)
end Omega.Option
namespace Omega.Std
export _root_.Std (LawfulBEqCmp LawfulBEqOrd LawfulEqCmp LawfulEqOrd OrientedCmp OrientedOrd ReflCmp ReflOrd TransCmp TransOrd instLawfulBEqCmpOfLawfulEqCmpOfLawfulBEq instLawfulBEqOrd instLawfulEqOrdProd instOrientedCmpCompareLex instOrientedCmpCompareOnOfOrientedOrd instOrientedOrdProd instReflCmpCompareLex instReflCmpCompareOnOfReflOrd instReflCmpOfOrientedCmp instReflOrdProd instTransCmpCompareLex instTransCmpCompareOnOfTransOrd instTransOrdProd)
end Omega.Std
namespace Omega.Std.LawfulBEqCmp
export _root_.Std.LawfulBEqCmp (casesOn compare_beq_eq_beq compare_eq_iff_beq equivBEq isEq_compare_eq_beq lawfulBEq lawfulEqCmp mk not_compare_eq_iff_beq_eq_false opposite rec recOn reflBEq)
end Omega.Std.LawfulBEqCmp
namespace Omega.Std.LawfulEqCmp
export _root_.Std.LawfulEqCmp (casesOn compare_beq_iff_eq compare_eq_iff_eq eq_of_compare mk opposite rec recOn toReflCmp)
end Omega.Std.LawfulEqCmp
namespace Omega.Std.OrientedCmp
export _root_.Std.OrientedCmp (casesOn eq_comm eq_swap eq_symm gt_iff_lt gt_of_lt gt_of_not_isGE isGE_antisymm isGE_eq_isLE isGE_iff_isLE isGE_of_isLE isGT_eq_isLT isLE_antisymm isLE_of_isGE lt_of_gt lt_of_not_isLE mk not_gt_of_gt not_gt_of_isGE not_isGE_of_gt not_isLE_of_lt not_lt_of_isLE not_lt_of_lt opposite rec recOn)
end Omega.Std.OrientedCmp
namespace Omega.Std.ReflCmp
export _root_.Std.ReflCmp (casesOn cmp_eq_of_eq compare_self isLE_rfl mk ne_of_cmp_ne_eq rec recOn)
end Omega.Std.ReflCmp
namespace Omega.Std.TransCmp
export _root_.Std.TransCmp (casesOn congr_left congr_right eq_trans gt_of_eq_of_gt gt_of_gt_of_eq gt_of_gt_of_gt gt_of_gt_of_isGE gt_of_isGE_of_gt gt_trans isGE_trans isLE_trans lt_of_eq_of_lt lt_of_isLE_of_lt lt_of_lt_of_eq lt_of_lt_of_isLE lt_trans mk opposite rec recOn toOrientedCmp)
end Omega.Std.TransCmp
