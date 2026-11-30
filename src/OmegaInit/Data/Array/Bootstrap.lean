module
public import Init.Data.Array.Bootstrap
public import OmegaInit.Data.Array.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.foldlM.eq_1 Array.foldlM.loop.congr_simp Array.foldlM.loop.eq_def Array.foldrM.eq_1 Array.foldrM.fold.congr_simp Array.foldrM.fold.eq_def)
end Omega
namespace Omega.Array
export _root_.Array (appendList_eq_append append_assoc append_empty append_eq_append empty_append foldlM_toList foldl_toList foldrM_eq_reverse_foldlM_toList foldrM_toList foldr_toList toListAppend_eq toListImpl_eq toList_append toList_appendList toList_empty toList_pop toList_push)
end Omega.Array
