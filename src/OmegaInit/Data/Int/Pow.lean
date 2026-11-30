module
public import Init.Data.Int.Pow
public import OmegaInit.Data.Int.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Int
export _root_.Int (mul_pow natAbs_pow natCast_pow negSucc_pow pow_lt_pow_of_lt pow_ne_zero pow_nonneg pow_pos pow_succ pow_zero toNat_pow_of_nonneg two_pow_pred_sub_two_pow zero_pow)
end Omega.Int
