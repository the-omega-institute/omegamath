module
public import Init.Data.List.OfFn
public import OmegaInit.Data.Fin.Fold
public import OmegaInit.Data.List.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.ofFn.eq_1)
end Omega
namespace Omega.Fin
export _root_.Fin (foldl_cons_eq_append foldr_cons_eq_append)
end Omega.Fin
namespace Omega.List
export _root_.List (getElem?_ofFn getElem_ofFn getLast_ofFn head_ofFn idRun_ofFnM length_ofFn map_ofFn mem_ofFn ofFn ofFnM ofFnM_pure ofFnM_pure_comp ofFnM_zero ofFn_add ofFn_eq_nil_iff ofFn_getElem ofFn_succ ofFn_succ_last ofFn_zero)
end Omega.List
