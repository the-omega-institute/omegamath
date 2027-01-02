module
prelude
import OmegaInit.Data.Int.Basic
public import Init

/-! A mixed file may load Omega's library before Lean's `Init`. Lean's own declarations keep
their attributes in such a file. The termination proof runs the macros of `Init.WFTactics`. The
last example needs the reducibility status that Lean gives the instance `USize.decLt`. -/

set_option autoImplicit false

namespace OmegaChecks.HostOrder

def halvings (n : Nat) : Nat := if h : n ≤ 1 then 0 else halvings (n / 2) + 1
termination_by n
decreasing_by simp_wf; exact Nat.div_lt_self (by omega) (by decide)

example : halvings 1 = 0 := by simp [halvings]

example (a b : USize) : (inferInstance : Decidable (a < b)) = USize.decLt a b := by
  with_reducible_and_instances rfl

end OmegaChecks.HostOrder
