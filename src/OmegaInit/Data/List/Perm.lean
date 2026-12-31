module
public import Init.Data.List.Perm
public import OmegaInit.Data.List.Attach
public import OmegaInit.Data.List.Lemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.Nodup.length_le_of_subset List.Nodup.perm List.foldl.eq_1 List.foldl.eq_2 List.foldl.eq_def List.isEmpty.eq_1 List.isEmpty.eq_2 List.isPerm.eq_1 List.isPerm.eq_2 List.modifyTailIdx.eq_1)
end Omega
namespace Omega.List
export _root_.List (concat_perm cons_append_cons_perm cons_perm_iff_perm_erase countP_eq_countP_filter_add exists_perm_sublist filter_append_perm instTransPerm isPerm_iff isSetoid nil_perm not_perm_cons_nil not_perm_nil_cons perm_append_comm perm_append_comm_assoc perm_append_left_iff perm_append_right_iff perm_append_singleton perm_comm perm_cons perm_cons_append_cons perm_cons_erase perm_ext_iff_of_nodup perm_iff_count perm_insertIdx perm_insert_swap perm_inv_core perm_middle perm_nil perm_replicate perm_singleton replicate_perm reverse_perm singleton_perm singleton_perm_singleton)
end Omega.List
namespace Omega.List.Pairwise
export _root_.List.Pairwise (perm)
end Omega.List.Pairwise
namespace Omega.List.Perm
export _root_.List.Perm (all_eq any_eq append append_cons append_left append_right congr_left congr_right cons_inv contains_eq count countP_congr countP_eq count_eq drop eq_nil eq_of_pairwise eq_singleton eqv erase eraseP filter filterMap flatMap_right flatten foldl_eq' foldr_eq' insert isEmpty_eq length_eq map mem_iff nil_eq nodup nodup_iff of_eq pairwise pairwise_iff pmap prod_nat recOnSwap' rec_heq refl rfl singleton_eq sizeOf_eq_sizeOf subset sum_nat swap' symm take unattach)
end Omega.List.Perm
namespace Omega.List.Sublist
export _root_.List.Sublist (exists_perm_append)
end Omega.List.Sublist
