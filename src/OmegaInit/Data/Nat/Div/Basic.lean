module
public import Init.Data.Nat.Div.Basic
public import OmegaInit.Core
public import OmegaInit.Data.NeZero
public import OmegaInit.WF

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Nat.div.go.congr_simp Nat.div.go.eq_1 Nat.mod.eq_1 Nat.mod.eq_2 Nat.modCore.go.congr_simp Nat.modCore.go.eq_1 dite.congr_simp)
end Omega
namespace Omega.Nat
export _root_.Nat (add_div_left add_div_right add_mod_left add_mod_right add_mul_div_left add_mul_div_right add_mul_mod_self_left add_mul_mod_self_right divExact divExact_eq_div div_add_mod div_div_eq_div_mul div_eq div_eq_ite div_eq_of_eq_mul_left div_eq_of_eq_mul_right div_eq_of_lt div_eq_of_lt_le div_eq_sub_div div_le_of_le_mul div_le_self div_lt_iff_lt_mul div_lt_self div_mul_le_self div_one div_self div_zero instDvd le_div_iff_mul_le modCore_eq modCore_eq_mod mod_add_div mod_def mod_eq mod_eq_ite mod_eq_of_lt mod_eq_sub_div_mul mod_eq_sub_mod mod_eq_sub_mul_div mod_le mod_lt_of_lt mod_one mod_self mod_zero mul_add_mod_self_left mul_add_mod_self_right mul_div_cancel mul_div_cancel_left mul_div_le mul_div_left mul_div_mul_left mul_div_mul_right mul_div_right mul_mod_left mul_mod_mul_left mul_mod_right mul_sub_div sub_mul_div_of_le zero_div zero_mod)
end Omega.Nat
