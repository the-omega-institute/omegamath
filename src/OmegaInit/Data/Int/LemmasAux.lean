module
public import Init.Data.Int.LemmasAux
public import OmegaInit.Data.Int.Lemmas

public section
namespace Omega.Int
export _root_.Int (zero_le_ofNat neg_natCast_le_natCast neg_natCast_le_ofNat neg_ofNat_le_ofNat
  neg_ofNat_le_natCast ofNat_add_out ofNat_mul_out ofNat_add_one_out natCast_inj natCast_sub
  natCast_le_zero natCast_nonpos_iff natCast_ne_zero natCast_ne_zero_iff_pos natCast_succ_pos)
end Omega.Int
