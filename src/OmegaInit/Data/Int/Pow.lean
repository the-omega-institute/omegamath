module
public import Init.Data.Int.Pow
public import OmegaInit.Data.Int.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Int
export _root_.Int (natAbs_pow natCast_pow negSucc_pow pow_nonneg pow_succ pow_zero toNat_pow_of_nonneg)
end Omega.Int
