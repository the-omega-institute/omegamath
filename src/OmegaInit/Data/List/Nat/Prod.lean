module
public import Init.Data.List.Nat.Prod
public import OmegaInit.Data.List.Basic
public import OmegaInit.Data.Zero

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.List
export _root_.List (prod_append_nat prod_eq_foldl_nat prod_eq_zero_iff_exists_zero_nat prod_pos_iff_forall_pos_nat prod_replicate_nat prod_reverse_nat)
end Omega.List
