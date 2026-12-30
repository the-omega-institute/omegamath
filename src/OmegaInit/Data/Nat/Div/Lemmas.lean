module
public import Init.Data.Nat.Div.Lemmas
public import OmegaInit.Core
public import OmegaInit.Data.Nat.Div.Basic
public import OmegaInit.Data.Nat.Dvd

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Nat
export _root_.Nat (base_induction div_add_div_le_add_div div_add_le_right div_le_div div_le_div_left div_le_iff_le_mul div_lt_of_lt div_mod_eq_div div_mod_eq_mod_div_mod div_pos ext_div_mod ext_div_mod_iff mod_eq_mod_iff mod_mod_eq_mod_mod_mod mod_mod_eq_mod_mod_mod_of_dvd mod_mod_eq_mod_mod_of_dvd mod_mod_eq_mod_of_lt_right mod_mod_of_dvd' succ_div succ_div_of_dvd succ_div_of_mod_eq_zero succ_div_of_mod_ne_zero succ_div_of_not_dvd)
end Omega.Nat
