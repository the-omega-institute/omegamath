module
public import Init.Data.Int.LemmasAux
public import OmegaInit.Data.Int.Lemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Int.ble'.eq_1 Int.blt'.eq_1)
end Omega
namespace Omega.Int
export _root_.Int (cast_id mul_le_mul_of_le_of_le_of_nonneg_of_nonneg mul_le_mul_of_le_of_le_of_nonneg_of_nonpos mul_le_mul_of_le_of_le_of_nonpos_of_nonneg mul_le_mul_of_le_of_le_of_nonpos_of_nonpos natAbs_pow_two natCast_inj natCast_le_zero natCast_ne_zero natCast_ne_zero_iff_pos natCast_nonpos_iff natCast_sub natCast_succ_pos neg_natCast_le_natCast neg_natCast_le_ofNat neg_ofNat_le_natCast neg_ofNat_le_ofNat ofNat_add_one_out ofNat_add_out ofNat_mul_out toNat_eq_zero toNat_sub' zero_le_ofNat)
end Omega.Int
