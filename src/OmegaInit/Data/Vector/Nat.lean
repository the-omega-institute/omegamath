module
public import Init.Data.Vector.Nat
public import OmegaInit.BinderPredicates
public import OmegaInit.Data.Vector.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Vector
export _root_.Vector (prod_append_nat prod_eq_foldl_nat prod_eq_zero_iff_exists_zero_nat prod_pos_iff_forall_pos_nat prod_replicate_nat prod_reverse_nat sum_append_nat sum_eq_foldl_nat sum_eq_zero_iff_forall_eq_nat sum_pos_iff_exists_pos_nat sum_replicate_nat sum_reverse_nat)
end Omega.Vector
