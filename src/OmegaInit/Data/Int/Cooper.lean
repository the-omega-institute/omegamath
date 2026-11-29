module
public import Init.Data.Int.Cooper
public import OmegaInit.Data.Int.Gcd

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Int.Cooper.resolve_left'.congr_simp Int.add_of_le.congr_simp)
end Omega
namespace Omega.Int
export _root_.Int (add_of_le cooper_resolution_dvd_left cooper_resolution_dvd_right dvd_emod_add_of_dvd_add dvd_mul_emod_add_of_dvd_mul_add dvd_of_mul_dvd)
end Omega.Int
namespace Omega.Int.Cooper
export _root_.Int.Cooper (le_mul_resolve_left_inv le_zero_resolve_left mul_resolve_left_inv_le resolve_left resolve_left' resolve_left_dvd₁ resolve_left_dvd₂ resolve_left_eq resolve_left_ineq resolve_left_inv resolve_left_inv_dvd resolve_left_lt_lcm)
end Omega.Int.Cooper
