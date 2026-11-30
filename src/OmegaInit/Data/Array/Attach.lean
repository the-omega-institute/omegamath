module
public import Init.Data.Array.Attach
public import OmegaInit.Data.Array.Lemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.attachWith.congr_simp Array.attachWith_map.match_1 Array.attach_push.match_1 Array.pmap.congr_simp List.attachWith_mem_toArray.match_1)
end Omega
namespace Omega.Array
export _root_.Array (all_subtype any_subtype attach attachWith attachWith_append attachWith_eq_map_attach attachWith_map attachWith_push attachWith_reverse attach_map_subtype_val attach_map_val attach_push back?_attach back?_attachWith back?_pmap countP_attachWith countP_pmap count_attachWith filter_attachWith find?_subtype findSome?_subtype foldl_attachWith foldl_subtype foldl_subtype' foldr_subtype foldr_subtype' getElem?_pmap getElem_attach getElem_attachWith getElem_pmap map_attachWith map_attach_eq_pmap map_pmap map_subtype mem_attachWith pmap pmap_append pmap_attachWith pmap_congr_left pmap_eq_attachWith pmap_eq_map pmap_eq_map_attach pmap_eq_self pmap_map pmap_push pmap_reverse size_attach size_attachWith size_pmap size_unattach toList_attach toList_attachWith toList_pmap toList_unattach unattach unattach_append unattach_attach unattach_attachWith unattach_reverse)
end Omega.Array
namespace Omega.List
export _root_.List (attachWith_mem_toArray attachWith_toArray attach_toArray pmap_toArray unattach_toArray)
end Omega.List
