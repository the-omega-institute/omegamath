module
public import Init.Data.Array.Attach
public import OmegaInit.Data.Array.Lemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.attachWith_mem_toArray.match_1)
end Omega
namespace Omega.Array
export _root_.Array (attach attachWith getElem_attach getElem_attachWith getElem_pmap pmap pmap_eq_map_attach size_attach size_attachWith size_pmap size_unattach toList_attach toList_attachWith toList_unattach unattach unattach_attach)
end Omega.Array
namespace Omega.List
export _root_.List (attachWith_mem_toArray attach_toArray pmap_toArray unattach_toArray)
end Omega.List
