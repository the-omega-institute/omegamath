module
public import Init.Data.Option.Array
public import OmegaInit.Control.Lawful
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.Option.Lemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Option
export _root_.Option (foldlM_toArray foldl_toArray foldrM_toArray foldr_toArray forIn'_toArray forIn_toArray mem_toArray size_toArray size_toArray_eq_one_iff size_toArray_eq_zero_iff size_toArray_le toArray_bind toArray_eq_empty_iff toArray_eq_singleton_iff toArray_filter toArray_join toArray_map toArray_min toArray_toList toList_toArray)
end Omega.Option
