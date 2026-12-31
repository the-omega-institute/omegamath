module
public import Init.Data.List.MinMax
public import OmegaInit.Data.List.Attach
public import OmegaInit.Data.List.Basic
public import OmegaInit.Data.Subtype.Order

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.max.eq_1 List.max?.eq_1 List.max?.eq_2 List.min.eq_1 List.min?.eq_1 List.min?.eq_2)
end Omega
namespace Omega.List
export _root_.List (foldl_max foldl_max_eq_max foldl_min foldl_min_eq_min get_max? get_min? isSome_max?_iff isSome_max?_of_mem isSome_max?_of_ne_nil isSome_min?_iff isSome_min?_of_mem isSome_min?_of_ne_nil le_max_of_mem le_min?_iff le_min_iff max?_cons max?_cons' max?_eq_head? max?_eq_max?_attach max?_eq_none_iff max?_eq_some_iff max?_eq_some_iff_legacy max?_eq_some_iff_subtype max?_eq_some_max max?_le_iff max?_mem max?_nil max?_replicate max?_replicate_of_pos max?_singleton max_cons max_cons_cons max_cons_cons_nil max_eq_get_max? max_eq_head max_eq_iff max_le_iff max_mem max_replicate max_singleton min?_cons min?_cons' min?_eq_head? min?_eq_min?_attach min?_eq_none_iff min?_eq_some_iff min?_eq_some_iff_subtype min?_eq_some_min min?_mem min?_nil min?_replicate min?_replicate_of_pos min?_singleton min_cons min_cons_cons min_cons_cons_nil min_eq_get_min? min_eq_head min_eq_iff min_le_of_mem min_mem min_replicate min_singleton)
end Omega.List
