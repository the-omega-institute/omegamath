module
public import Init.Data.Fin.Fold
public import OmegaInit.Control.Lawful.Basic
public import OmegaInit.Data.Fin.Basic
public import OmegaInit.WF

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Fin.foldl.eq_1 Fin.foldl.eq_2 Fin.foldl.match_1 Fin.foldr.loop Fin.foldr.loop.match_1)
end Omega
namespace Omega.Fin
export _root_.Fin (foldl foldlM foldlM_pure foldlM_succ foldlM_zero foldl_succ foldl_zero foldr foldr_add foldr_succ foldr_succ_last foldr_zero)
end Omega.Fin
