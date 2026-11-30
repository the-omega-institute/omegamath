module
public import Init.Data.List.Perm
public import OmegaInit.Data.List.Lemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.foldl.eq_def List.isEmpty.eq_1 List.isEmpty.eq_2)
end Omega
namespace Omega.List
export _root_.List (concat_perm nil_perm not_perm_cons_nil not_perm_nil_cons perm_append_comm perm_append_comm_assoc perm_append_left_iff perm_append_right_iff perm_append_singleton perm_comm perm_cons perm_inv_core perm_middle perm_nil reverse_perm)
end Omega.List
namespace Omega.List.Pairwise
export _root_.List.Pairwise (perm)
end Omega.List.Pairwise
namespace Omega.List.Perm
export _root_.List.Perm (append append_cons append_left append_right congr_left congr_right cons_inv drop eq_nil eq_of_pairwise length_eq map mem_iff nil_eq of_eq pairwise_iff recOnSwap' refl rfl subset swap' symm take)
end Omega.List.Perm
