module
public import Init.Data.Fin.Fold
public import OmegaInit.Control.Lawful.Basic
public import OmegaInit.Data.Fin.Basic
public import OmegaInit.WF

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Fin.foldl.eq_1 Fin.foldl.eq_2 Fin.foldl.eq_def Fin.foldl.loop Fin.foldl.match_1 Fin.foldr.loop Fin.foldr.loop.congr_simp Fin.foldr.loop.eq_1 Fin.foldr.loop.eq_2 Fin.foldr.loop.eq_def Fin.foldr.loop.match_1 Fin.last.eq_1)
end Omega
namespace Omega.Fin
export _root_.Fin (foldl foldlM foldlM_congr foldlM_pure foldlM_succ foldlM_zero foldlTR foldl_add foldl_congr foldl_eq_foldlM foldl_rev foldl_succ foldl_succ_last foldl_zero foldr foldrM foldrM_congr foldrM_pure foldrM_succ_last foldrM_zero foldr_add foldr_congr foldr_eq_foldrM foldr_rev foldr_succ foldr_succ_last foldr_zero)
end Omega.Fin
