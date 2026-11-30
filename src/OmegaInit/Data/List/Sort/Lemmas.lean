module
public import Init.Data.List.Sort.Lemmas
public import OmegaInit.Data.Bool
public import OmegaInit.Data.List.Sort.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.zipIdx.eq_1 List.zipIdx.eq_2 List.zipIdx.eq_def)
end Omega
namespace Omega.List
export _root_.List (cons_merge_cons cons_merge_cons_neg cons_merge_cons_pos length_merge length_mergeSort map_merge map_mergeSort mem_merge mem_mergeSort mem_merge_left mem_merge_right mergeSort_append mergeSort_cons mergeSort_nil mergeSort_of_pairwise mergeSort_pair mergeSort_perm mergeSort_singleton mergeSort_zipIdx merge_of_le merge_perm_append merge_stable pair_sublist_mergeSort pairwise_merge pairwise_mergeSort sublist_mergeSort zipIdxLE_total zipIdxLE_trans)
end Omega.List
namespace Omega.List.MergeSort.Internal
export _root_.List.MergeSort.Internal (splitInTwo_cons_cons_zipIdx_fst splitInTwo_cons_cons_zipIdx_snd splitInTwo_fst splitInTwo_fst_append_splitInTwo_snd splitInTwo_fst_le_splitInTwo_snd splitInTwo_fst_pairwise splitInTwo_snd splitInTwo_snd_pairwise)
end Omega.List.MergeSort.Internal
namespace Omega.List.Perm
export _root_.List.Perm (merge)
end Omega.List.Perm
