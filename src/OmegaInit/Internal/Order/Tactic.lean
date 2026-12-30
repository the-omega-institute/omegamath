module
public import Init.Internal.Order.Tactic
public meta import OmegaInit.Notation

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Order
export _root_.Lean.Order (monotonicity)
attribute [scoped tactic_parser] _root_.Lean.Order.monotonicity
end Omega.Lean.Order
