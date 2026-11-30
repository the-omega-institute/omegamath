module
public import Init.Data.List.ToArray
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.List.Monadic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.back!.eq_1 Array.back.congr_simp Array.back.eq_1 Array.back?.eq_1 Array.find?.eq_1 Array.findIdx.eq_1 Array.findSome?.eq_1 Array.findSomeM?.eq_1 Array.flatMap.eq_1 Array.forIn'.eq_1 Array.forIn'.loop.congr_simp Array.forIn'.loop.eq_1 Array.forIn'.loop.eq_2 Array.forIn'.loop.eq_def Array.forM.eq_1 Array.insertIdx.congr_simp Array.isEmpty.eq_1 Array.isPrefixOfAux.congr_simp Array.prod.eq_1 Array.setIfInBounds.eq_1 Array.sum.eq_1 Array.swap.eq_1 Array.zipWith.eq_1 Array.zipWithMAux.eq_1 List.find?.eq_1 List.find?.eq_2 List.find?.eq_def List.prod.eq_1 List.sum.eq_1)
end Omega
namespace Omega.Array
export _root_.Array (flatMap_empty getLast!_toList getLast?_toList getLast_toList replicate_eq_toArray_replicate swap_def toList_set toList_swap)
end Omega.Array
namespace Omega.List
export _root_.List (append_toArray back!_toArray back?_toArray back_toArray eq_toArray_iff eraseIdxIfInBounds_toArray eraseIdx_toArray eraseP_toArray erase_toArray finIdxOf?_toArray find?_toArray findFinIdx?_toArray findIdx?_toArray findIdx_toArray findSome?_toArray findSomeRevM?_toArray flatMap_toArray flatMap_toArray_cons foldlM_toArray foldlM_toArray' foldl_toArray foldl_toArray' foldrM_toArray foldrM_toArray' foldr_toArray foldr_toArray' forIn'_loop_toArray forIn'_toArray forIn_toArray forM_toArray forM_toArray' idxOf?_toArray idxOf_toArray insertIdxIfInBounds_toArray insertIdx_toArray isEmpty_toArray isPrefixOfAux_toArray_succ isPrefixOfAux_toArray_succ' isPrefixOfAux_toArray_zero isPrefixOf_toArray leftpad_toArray popWhile_toArray pop_toArray prod_toArray push_append_toArray push_toArray push_toArray_fun replace_toArray rightpad_toArray setIfInBounds_toArray set_toArray size_toArrayAux sum_toArray swap_toArray takeWhile_toArray toArray_appendList toArray_cons toArray_eq_iff toArray_inj toArray_replicate toArray_singleton zipWithAll_toArray zipWithMAux_toArray_succ zipWithMAux_toArray_succ' zipWith_toArray zip_toArray)
end Omega.List
