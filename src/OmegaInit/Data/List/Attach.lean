module
public import Init.Data.List.Attach
public import OmegaInit.Data.List.Basic
public import OmegaInit.Data.List.Lemmas
public import OmegaInit.Prelude
public import OmegaInit.WF

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.attach.eq_1 List.attachWith.congr_simp List.attachWith.eq_1 List.attachWith_map.match_1 List.attach_cons.match_1 List.pmap.congr_simp List.pmap.eq_1 List.pmap.eq_2 List.pmap.match_1 List.reverse_attach.match_1 wfParam.eq_1)
end Omega
namespace Omega.List
export _root_.List (all_subtype any_subtype attach attachWith attachWith_append attachWith_cons attachWith_eq_map_attach attachWith_eq_nil_iff attachWith_map attachWith_map_subtype_val attachWith_map_val attachWith_reverse attach_cons attach_eq_nil_iff attach_map_subtype_val attach_map_val countP_attachWith count_attachWith filter_attachWith find?_subtype findSome?_subtype foldl_attachWith foldl_subtype foldr_subtype getElem?_pmap getElem_attach getElem_attachWith getElem_pmap getLast?_attach getLast?_attachWith getLast?_pmap getLast_attachWith head_attachWith length_attach length_attachWith length_pmap length_unattach map_attachWith map_pmap map_subtype mem_attach mem_attachWith mem_pmap mem_pmap_of_mem mem_unattach pmap pmap_append pmap_congr_left pmap_eq_attachWith pmap_eq_map pmap_eq_map_attach pmap_eq_nil_iff pmap_eq_self pmap_map pmap_reverse reverse_attach reverse_attachWith reverse_pmap unattach unattach_append unattach_attach unattach_attachWith unattach_reverse)
end Omega.List
