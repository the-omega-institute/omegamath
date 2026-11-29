module
public import Init.Data.Array.Monadic
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.Array.Lemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.filterMapM.eq_1)
end Omega
namespace Omega.Array
export _root_.Array (allM_pure anyM_pure filterM_congr filterMapM_congr filterRevM_congr findM?_pure findSomeM?_pure flatMapM_congr foldlM_map forIn'_map forM_append forM_congr idRun_mapM mapM_map mapM_pure map_toList_inj)
end Omega.Array
