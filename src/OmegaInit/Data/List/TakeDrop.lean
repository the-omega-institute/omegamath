module
public import Init.Data.List.TakeDrop
public import OmegaInit.Data.List.Basic
public import OmegaInit.GetElem

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.splitAt.eq_1)
end Omega
namespace Omega.List
export _root_.List (drop_eq_getElem_cons drop_left drop_length drop_of_length_le length_drop splitAt_eq take_append_drop take_drop take_left take_length take_of_length_le)
end Omega.List
