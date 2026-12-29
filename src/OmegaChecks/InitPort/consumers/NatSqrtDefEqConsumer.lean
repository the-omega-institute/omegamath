import OmegaInit.Data.Nat.Sqrt.Lemmas

namespace NatSqrtDefEqConsumer

set_option backward.defeqAttrib.useBackward true in
theorem expanded : type_of% @Omega.Nat.sqrt.eq_1 := by
  intro n
  conv =>
    lhs
    dsimp only [Omega.Nat.sqrt.eq_1]
    fail_if_success guard_target =ₛ Omega.Nat.sqrt n

/-- info: 'NatSqrtDefEqConsumer.expanded' does not depend on any axioms -/
#guard_msgs in
#print axioms expanded

set_option backward.defeqAttrib.useBackward false in
example (n : Nat) : Omega.Nat.sqrt n = Omega.Nat.sqrt n := by
  conv =>
    lhs
    try dsimp only [Omega.Nat.sqrt.eq_1]
    guard_target =ₛ Omega.Nat.sqrt n

end NatSqrtDefEqConsumer
