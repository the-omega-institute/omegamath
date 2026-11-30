module
public import Init.Data.List.ToArray
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.List.Monadic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.back.congr_simp Array.find?.eq_1 Array.findIdx.eq_1 Array.findSome?.eq_1 Array.findSomeM?.eq_1 Array.forIn'.loop.eq_1 Array.forIn'.loop.eq_2 Array.forM.eq_1 Array.insertIdx.congr_simp)
end Omega
namespace Omega.Array
export _root_.Array (replicate_eq_toArray_replicate swap_def toList_set toList_swap)
end Omega.Array
namespace Omega.List
export _root_.List (append_toArray back!_toArray back?_toArray back_toArray eraseIdx_toArray eraseP_toArray erase_toArray finIdxOf?_toArray find?_toArray findFinIdx?_toArray findIdx?_toArray findIdx_toArray findSome?_toArray findSomeRevM?_toArray flatMap_toArray flatMap_toArray_cons foldlM_toArray foldl_toArray' foldrM_toArray foldr_toArray foldr_toArray' forIn'_toArray forIn_toArray forM_toArray forM_toArray' idxOf?_toArray idxOf_toArray insertIdx_toArray isEmpty_toArray pop_toArray prod_toArray push_append_toArray push_toArray replace_toArray setIfInBounds_toArray sum_toArray swap_toArray toArray_replicate zipWithAll_toArray zipWith_toArray zip_toArray)
end Omega.List
