module
public import Init.Data.Vector.Lemmas
public import OmegaInit.Data.Nat.Lemmas
public import OmegaInit.Data.Vector.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Vector
export _root_.Vector (eq_mk eraseIdx_mk ext flatMap_replicate flatten_replicate_replicate flatten_replicate_singleton foldlM_toArray foldlM_toList foldl_toList getElem?_eq_getElem getElem?_extract getElem?_flatMap getElem?_flatten getElem?_mk getElem_cast getElem_extract getElem_flatMap getElem_flatten getElem_mk getElem_replicate getElem_reverse mem_mk mem_toList_iff mk_eq mk_isEqv_mk prod_eq_foldr prod_reverse prod_toArray prod_toList replicate_eq_mk_replicate sum_eq_foldr sum_reverse sum_toArray sum_toList toArray_beq_toArray toArray_inj toArray_toList toList_reverse toList_toArray)
end Omega.Vector
