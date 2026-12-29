module
public import Init.Data.Order.FactoriesExtra
public import OmegaInit.Data.Order.Classes
public import OmegaInit.Data.Order.ClassesExtra
public import OmegaInit.Data.Order.Ord

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (DecidableLE.ofOrd DecidableLE.ofOrd.match_1 DecidableLT.ofOrd)
end Omega
namespace Omega.BEq
export _root_.BEq (ofOrd)
end Omega.BEq
namespace Omega.LE
export _root_.LE (ofOrd)
end Omega.LE
namespace Omega.LT
export _root_.LT (ofOrd)
end Omega.LT
namespace Omega.Std
export _root_.Std (compare_eq_eq compare_eq_gt compare_eq_lt compare_ne_eq compare_ne_eq_iff_ne instLawfulOrderBEq_ofOrd instLawfulOrderLT_ofOrd instLawfulOrderOrd_ofOrd isGE_compare isLE_compare)
end Omega.Std
