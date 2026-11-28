module
public import Init.Data.Nat.Coprime
public import OmegaInit.Data.Nat.Gcd

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Nat.Coprime.coprime_div_left Nat.Coprime.coprime_div_right Nat.Coprime.coprime_dvd_left Nat.Coprime.coprime_dvd_right Nat.Coprime.coprime_mul_left Nat.Coprime.coprime_mul_left_right Nat.Coprime.coprime_mul_right Nat.Coprime.coprime_mul_right_right Nat.Coprime.dvd_of_dvd_mul_left Nat.Coprime.dvd_of_dvd_mul_right Nat.Coprime.eq_1 Nat.Coprime.eq_one_of_dvd Nat.Coprime.gcd_both Nat.Coprime.gcd_eq_one Nat.Coprime.gcd_left Nat.Coprime.gcd_mul Nat.Coprime.gcd_mul_left_cancel Nat.Coprime.gcd_mul_left_cancel_right Nat.Coprime.gcd_mul_right_cancel Nat.Coprime.gcd_mul_right_cancel_right Nat.Coprime.gcd_right Nat.Coprime.mul_dvd_of_dvd_of_dvd Nat.Coprime.mul_gcd Nat.Coprime.mul_left Nat.Coprime.mul_right Nat.Coprime.pow Nat.Coprime.pow_left Nat.Coprime.pow_right Nat.Coprime.symm)
end Omega
namespace Omega.Nat
export _root_.Nat (Coprime coprime_comm coprime_div_gcd_div_gcd coprime_iff_gcd_eq_one coprime_mul_iff_left coprime_mul_iff_right coprime_one_left coprime_one_right coprime_self coprime_zero_left coprime_zero_right exists_coprime exists_coprime' gcd_mul_gcd_of_coprime_of_mul_eq_mul instDecidableCoprime not_coprime_of_dvd_of_dvd)
end Omega.Nat
