module
public import Init.Data.List.MinMax
public import OmegaInit.Data.List.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.max?.eq_2 List.min?.eq_2)
end Omega
namespace Omega.List
export _root_.List (isSome_max?_of_mem isSome_min?_of_mem le_max_of_mem le_min?_iff max?_cons max?_eq_some_iff max?_eq_some_max max?_le_iff max?_mem min?_cons min?_eq_some_iff min?_eq_some_min min?_mem min_le_of_mem)
end Omega.List
