module
prelude
public import Init.Tactics

/-! The hosted elaborator reads default tactics as values of its native syntax type. -/

namespace OmegaChecks.InitCompiler.HostedLexDefault

private def comparator (x : Bool := by exact fun a b => @Decidable.decide (_root_.Omega.LT.lt a b) _) :=
  x

/-- The Boolean comparison uses the strict order and the decision procedure at the call site. -/
public meta def tactic : Lean.Syntax := comparator._auto_1

private def reflexiveArgument (x : Bool := by exact _root_.rfl) := x

/-- Reflexivity of the strict equality type used in bitwise default arguments. -/
public meta def reflexivity : Lean.Syntax := reflexiveArgument._auto_1

end OmegaChecks.InitCompiler.HostedLexDefault
