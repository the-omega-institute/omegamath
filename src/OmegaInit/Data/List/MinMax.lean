module
public import Init.Data.List.MinMax
public import OmegaInit.Data.List.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.max?.eq_2 List.min?.eq_2)
end Omega
namespace Omega.List
export _root_.List (foldl_max foldl_min isSome_max?_iff isSome_max?_of_mem isSome_max?_of_ne_nil isSome_min?_iff isSome_min?_of_mem isSome_min?_of_ne_nil le_max_of_mem le_min?_iff max?_cons max?_eq_none_iff max?_eq_some_iff max?_eq_some_max max?_le_iff max?_mem max?_replicate max_cons_cons max_eq_get_max? max_singleton min?_cons min?_eq_none_iff min?_eq_some_iff min?_eq_some_min min?_mem min?_replicate min_eq_get_min? min_le_of_mem min_singleton)
end Omega.List
