module
public import Init.Data.Fin.Fold
public import OmegaInit.Data.Fin.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Fin.foldl.eq_1 Fin.foldl.eq_2 Fin.foldl.match_1 Fin.foldr.loop Fin.foldr.loop.match_1)
end Omega
namespace Omega.Fin
export _root_.Fin (foldl foldl_succ foldl_zero foldr)
end Omega.Fin
