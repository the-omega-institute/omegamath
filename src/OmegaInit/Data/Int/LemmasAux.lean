module
public import Init.Data.Int.LemmasAux
public import OmegaInit.Data.Int.Lemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Int
export _root_.Int (natCast_inj natCast_le_zero natCast_ne_zero natCast_ne_zero_iff_pos natCast_nonpos_iff natCast_sub natCast_succ_pos neg_natCast_le_natCast neg_natCast_le_ofNat neg_ofNat_le_natCast neg_ofNat_le_ofNat ofNat_add_one_out ofNat_add_out ofNat_mul_out toNat_eq_zero toNat_sub' zero_le_ofNat)
end Omega.Int
