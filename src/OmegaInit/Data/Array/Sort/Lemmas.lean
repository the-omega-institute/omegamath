module
public import Init.Data.Array.Sort.Lemmas
public import OmegaInit.Data.Array.Perm
public import OmegaInit.Data.Array.Sort.Basic
public import OmegaInit.Data.List.Sort.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.mergeSort_zipIdx.match_1 Subarray.mergeSort_eq_mergeSort_toArray Subarray.mergeSort_toArray Subarray.toList_mergeSort)
end Omega
namespace Omega.Array
export _root_.Array (map_mergeSort mem_mergeSort mergeSort_empty mergeSort_eq_toArray_mergeSort_toList mergeSort_of_pairwise mergeSort_perm mergeSort_singleton mergeSort_zipIdx pair_sublist_mergeSort pairwise_mergeSort size_mergeSort sublist_mergeSort toList_mergeSort)
end Omega.Array
