module
public import Init.Data.List.Nat.Pairwise
public import OmegaInit.Data.List.FinRange
public import OmegaInit.Data.List.Find
public import OmegaInit.GetElem

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.Nodup.idxOf_getElem)
end Omega
namespace Omega.List
export _root_.List (map_getElem_sublist nodup_finRange pairwise_le_finRange pairwise_lt_finRange sublist_eq_map_getElem)
end Omega.List
