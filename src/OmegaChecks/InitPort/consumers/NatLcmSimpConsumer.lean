import OmegaInit.Data.Nat.Lcm

namespace NatLcmSimpConsumer

theorem atZero (p : Nat → Prop) (n : Nat) (h : p 0) : p (Omega.Nat.lcm n 0) := by
  simp
  exact h

theorem product : type_of% @Omega.Nat.gcd_mul_lcm := by
  intros
  conv => lhs; simp

/-- info: 'NatLcmSimpConsumer.atZero' does not depend on any axioms -/
#guard_msgs in
#print axioms atZero

/-- info: 'NatLcmSimpConsumer.product' does not depend on any axioms -/
#guard_msgs in
#print axioms product

end NatLcmSimpConsumer
