module
public import Init.Data.Int.DivMod.Lemmas
public import OmegaInit.Data.Int.DivMod.Basic
public import OmegaInit.Data.Nat.Div.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Int
export _root_.Int (decidableDvd dvd_add dvd_add_left dvd_add_mul_self dvd_add_right dvd_add_self_mul dvd_sub ediv_le_of_le_mul ediv_mul_le ediv_one ediv_pos_of_pos_of_dvd emod_eq_emod_iff_emod_sub_eq_zero emod_sub_emod eq_zero_of_ediv_eq_zero le_ediv_of_mul_le le_of_mul_le_mul_left le_of_mul_le_mul_right lt_ediv_add_one_mul_self lt_of_mul_lt_mul_left lt_of_mul_lt_mul_right mul_dvd_mul natAbs_ediv_of_dvd natAbs_tdiv ofNat_dvd_right sub_emod_emod tdiv_eq_ediv tdiv_eq_ediv_of_nonneg tdiv_eq_zero_iff_natAbs_lt_or_eq_zero tdiv_zero tmod_add_mul_tdiv tmod_add_tdiv_mul)
end Omega.Int
