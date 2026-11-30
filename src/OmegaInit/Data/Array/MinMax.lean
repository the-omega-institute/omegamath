module
public import Init.Data.Array.MinMax
public import OmegaInit.Data.Array.Lemmas
public import OmegaInit.Data.Order.Classes

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.max.congr_simp Array.min.congr_simp)
end Omega
namespace Omega.Array
export _root_.Array (foldl_max foldl_max_eq_max foldl_min foldl_min_eq_min get_max? get_min? isSome_max?_iff isSome_max?_of_mem isSome_max?_of_ne_empty isSome_min?_iff isSome_min?_of_mem isSome_min?_of_ne_empty le_max_of_mem le_min?_iff le_min_iff max max? max?_empty max?_eq_none_iff max?_eq_some_iff max?_eq_some_max max?_le_iff max?_mem max?_replicate max?_replicate_of_pos max?_singleton max?_singleton_append max?_singleton_append' max?_toList max_eq_get_max? max_eq_iff max_eq_max_toList max_le_iff max_mem max_replicate max_toList min min? min?_empty min?_eq_none_iff min?_eq_some_iff min?_eq_some_min min?_mem min?_replicate min?_replicate_of_pos min?_singleton min?_singleton_append min?_singleton_append' min?_toList min_eq_get_min? min_eq_iff min_eq_min_toList min_le_of_mem min_mem min_replicate min_toList)
end Omega.Array
namespace Omega.List
export _root_.List (max?_toArray max_eq_max_toArray max_toArray min?_toArray min_eq_min_toArray min_toArray)
end Omega.List
