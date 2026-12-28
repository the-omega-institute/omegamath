module
public import Init.Data.Ord.Array
public import OmegaInit.Data.Ord.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Array
export _root_.Array (compareLex compareLex_eq_compareLex_toList compare_eq_compareLex compare_eq_compare_toList instOrd)
end Omega.Array
namespace Omega.List
export _root_.List (compareLex_eq_compareLex_toArray compare_eq_compare_toArray)
end Omega.List
