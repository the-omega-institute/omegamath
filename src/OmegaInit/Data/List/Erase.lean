module
public import Init.Data.List.Erase
public import OmegaInit.Data.List.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.List
export _root_.List (eraseIdx_eq_take_drop_succ eraseIdx_sublist eraseIdx_zero length_eraseIdx length_eraseIdx_le length_eraseIdx_of_lt)
end Omega.List
