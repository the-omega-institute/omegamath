module
public import Init.Data.List.Find
public import OmegaInit.Data.List.Attach
public import OmegaInit.Data.List.Basic
public import OmegaInit.Data.Option.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.finIdxOf?.eq_1 List.findFinIdx?.eq_1 List.findFinIdx?.go.eq_def List.findIdx.go.eq_def List.findIdx?.go.eq_def List.idxOf.eq_1)
end Omega
namespace Omega.List
export _root_.List (finIdxOf?_nil find?_cons_of_neg find?_cons_of_pos find?_eq_none find?_eq_some_iff_append findFinIdx?_nil findIdx?_cons findIdx?_eq_map_findFinIdx?_val findIdx?_eq_some_iff_findIdx_eq findIdx?_go_eq_map_findFinIdx?_go_val findIdx?_nil findIdx_cons findIdx_eq_getD_findIdx? findIdx_le_findIdx findSome?_cons_of_isNone findSome?_cons_of_isSome findSome?_guard idxOf?_cons idxOf?_eq_map_finIdxOf?_val idxOf?_nil idxOf_cons idxOf_cons_self)
end Omega.List
