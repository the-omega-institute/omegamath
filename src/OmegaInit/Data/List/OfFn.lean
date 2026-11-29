module
public import Init.Data.List.OfFn
public import OmegaInit.Data.Fin.Fold
public import OmegaInit.Data.List.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Fin
export _root_.Fin (foldl_cons_eq_append)
end Omega.Fin
namespace Omega.List
export _root_.List (idRun_ofFnM ofFn ofFnM ofFnM_pure ofFnM_pure_comp ofFnM_zero ofFn_succ ofFn_zero)
end Omega.List
