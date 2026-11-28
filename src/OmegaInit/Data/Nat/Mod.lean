module
public import Init.Data.Nat.Mod
public import OmegaInit.Core

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Nat
export _root_.Nat (div_lt_of_lt_mul lt_of_mul_lt_mul_left lt_of_mul_lt_mul_right mod_mul mod_mul_left_div_self mod_mul_left_mod mod_mul_right_div_self mod_mul_right_mod mod_pow_succ mul_lt_mul_left mul_lt_mul_right two_pow_mod_two_eq_one two_pow_mod_two_eq_zero)
end Omega.Nat
