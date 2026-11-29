module
public import Init.Data.Int.DivMod.Lemmas
public import OmegaInit.Data.Int.DivMod.Basic
public import OmegaInit.Data.Nat.Div.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Int
export _root_.Int (decidableDvd emod_eq_emod_iff_emod_sub_eq_zero natAbs_tdiv tdiv_eq_ediv tdiv_eq_ediv_of_nonneg tdiv_eq_zero_iff_natAbs_lt_or_eq_zero tdiv_zero tmod_add_mul_tdiv tmod_add_tdiv_mul)
end Omega.Int
