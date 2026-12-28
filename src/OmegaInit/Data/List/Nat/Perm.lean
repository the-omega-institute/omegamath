module
public import Init.Data.List.Nat.Perm
public import OmegaInit.GetElem

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.List
export _root_.List (set_set_perm)
end Omega.List
namespace Omega.List.Perm
export _root_.List.Perm (drop_of_getElem? take_of_getElem?)
end Omega.List.Perm
