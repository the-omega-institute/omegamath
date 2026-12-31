module
public import Init.Data.List.FinRange
public import OmegaInit.Data.List.Control
public import OmegaInit.Data.List.OfFn

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Fin
export _root_.Fin (foldlM_eq_foldlM_finRange foldl_eq_finRange_foldl foldrM_eq_foldrM_finRange foldr_eq_finRange_foldr)
end Omega.Fin
namespace Omega.List
export _root_.List (finRange finRange_reverse finRange_succ finRange_succ_last finRange_zero getElem_finRange length_finRange mem_finRange)
end Omega.List
