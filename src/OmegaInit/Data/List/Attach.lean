module
public import Init.Data.List.Attach
public import OmegaInit.Data.List.Basic
public import OmegaInit.Data.List.Lemmas
public import OmegaInit.Prelude
public import OmegaInit.WF

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.attach.eq_1 List.attachWith.eq_1 List.attach_cons.match_1 List.pmap.eq_1 List.pmap.eq_2 List.pmap.match_1 wfParam.eq_1)
end Omega
namespace Omega.List
export _root_.List (attach attachWith attachWith_cons attachWith_eq_map_attach attach_eq_nil_iff attach_map_subtype_val attach_map_val getElem_attach getElem_attachWith getElem_pmap length_attach length_attachWith length_pmap length_unattach map_pmap mem_attach mem_pmap pmap pmap_congr_left pmap_eq_map pmap_eq_map_attach pmap_eq_nil_iff unattach unattach_attachWith)
end Omega.List
