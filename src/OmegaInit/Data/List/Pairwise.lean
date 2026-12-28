module
public import Init.Data.List.Pairwise
public import OmegaInit.Data.List.Attach

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.Nodup.count List.Nodup.count_of_mem List.Nodup.eq_1 List.Nodup.eq_of_getElem?_eq List.Nodup.eq_of_getElem_eq List.Nodup.getD_inj List.Nodup.getElem!_inj List.Nodup.getElem?_inj List.Nodup.getElem_inj List.Nodup.sublist)
end Omega
namespace Omega.List
export _root_.List (getD_inj getElem!_inj getElem?_inj getElem_inj nodup_append nodup_cons nodup_iff_count nodup_iff_count_eq_ite nodup_iff_count_of_mem nodup_iff_eq_of_getElem_eq nodup_iff_pairwise_ne nodup_nil nodup_replicate pairwise_and_iff pairwise_append pairwise_append_comm pairwise_filter pairwise_filterMap pairwise_flatMap pairwise_flatten pairwise_iff_forall_sublist pairwise_iff_getElem pairwise_map pairwise_middle pairwise_of_forall pairwise_of_forall_mem_list pairwise_of_forall_sublist pairwise_pair pairwise_pmap pairwise_replicate pairwise_reverse pairwise_singleton rel_of_pairwise_cons)
end Omega.List
namespace Omega.List.Pairwise
export _root_.List.Pairwise (and and_mem drop filter filterMap forall_of_forall_of_flip forall_sublist iff iff_of_mem imp imp_mem imp_of_mem imp₂ map of_cons of_map pmap rel_getElem_of_lt rel_of_mem_append rel_of_mem_take_of_mem_drop sublist tail take)
end Omega.List.Pairwise
namespace Omega.List.Sublist
export _root_.List.Sublist (nodup)
end Omega.List.Sublist
