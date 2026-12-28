module
public import Init.Data.Array.OfFn
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.List.OfFn

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Array
export _root_.Array (idRun_ofFnM map_ofFn mem_ofFn ofFnM ofFnM_pure ofFnM_pure_comp ofFnM_zero ofFn_add ofFn_eq_empty_iff ofFn_getElem ofFn_succ ofFn_succ' ofFn_zero toList_ofFn)
end Omega.Array
namespace Omega.List
export _root_.List (toArray_ofFn)
end Omega.List
