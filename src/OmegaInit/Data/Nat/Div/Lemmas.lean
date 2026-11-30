module
public import Init.Data.Nat.Div.Lemmas
public import OmegaInit.Core
public import OmegaInit.Data.Nat.Div.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Nat
export _root_.Nat (base_induction div_lt_of_lt div_mod_eq_div div_mod_eq_mod_div_mod div_pos mod_eq_mod_iff mod_mod_eq_mod_mod_mod mod_mod_eq_mod_mod_mod_of_dvd mod_mod_eq_mod_mod_of_dvd mod_mod_eq_mod_of_lt_right mod_mod_of_dvd' succ_div_of_mod_eq_zero succ_div_of_mod_ne_zero)
end Omega.Nat
