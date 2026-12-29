module
public import Init.Data.Option.List
public import OmegaInit.Control.Lawful.Basic
public import OmegaInit.Data.List.Control
public import OmegaInit.Data.Option.Lemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Option
export _root_.Option (foldlM_toList foldl_toList foldrM_toList foldr_toList forIn'_toList forIn_toList head?_toList length_toList length_toList_eq_one_iff length_toList_eq_zero_iff length_toList_le mem_toList pairwise_toList toList_bind toList_eq_nil_iff toList_eq_singleton_iff toList_filter toList_join toList_map toList_min)
end Omega.Option
