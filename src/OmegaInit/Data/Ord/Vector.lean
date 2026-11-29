module
public import Init.Data.Ord.Vector
public import OmegaInit.Data.Order.Ord
public import OmegaInit.Data.Vector.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Vector
export _root_.Vector (compareLex compareLex_eq_compareLex_toArray compareLex_eq_compareLex_toList compare_eq_compare_toArray compare_eq_compare_toList instLawfulBEqCmpCompareLex instLawfulBEqOrd instLawfulEqCmpCompareLex instLawfulEqOrd instOrd instOrientedCmpCompareLex instOrientedOrd instReflCmpCompareLex instReflOrd instTransCmpCompareLex instTransOrd)
end Omega.Vector
