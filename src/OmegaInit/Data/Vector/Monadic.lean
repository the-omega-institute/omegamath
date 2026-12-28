module
public import Init.Data.Vector.Monadic
public import OmegaInit.Data.Vector.Attach

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Vector.foldlM_attachWith.match_1 Vector.forIn'_eq_foldlM.match_1)
end Omega
namespace Omega.Vector
export _root_.Vector (allM_pure anyM_pure findM?_pure findSomeM?_pure foldlM_attachWith foldlM_map foldrM_attachWith foldrM_map forIn'_map forIn'_pure_yield_eq_foldl forIn_map forIn_pure_yield_eq_foldl forM_append forM_congr forM_map idRun_forIn'_yield_eq_foldl idRun_forIn_yield_eq_foldl mapM_congr mapM_map mapM_mk_empty mapM_pure)
end Omega.Vector
