module
prelude
public import Init.Tactics
public import Init.Grind.Ring.Basic

/-! The hosted elaborator reads default tactics as values of its native syntax type. -/

namespace OmegaChecks.InitCompiler.HostedLexDefault

private def comparator (x : Bool := by exact fun a b => @Decidable.decide (_root_.Omega.LT.lt a b) _) :=
  x

/-- The Boolean comparison uses the strict order and the decision procedure at the call site. -/
public meta def tactic : Lean.Syntax := comparator._auto_1

private def reflexiveArgument (x : Bool := by exact _root_.rfl) := x

/-- Reflexivity of the strict equality type used in bitwise default arguments. -/
public meta def reflexivity : Lean.Syntax := reflexiveArgument._auto_1

public meta def ringIntros : Lean.Syntax := Lean.Grind.Semiring.ofNat_succ._autoParam
public meta def ringOneMul : Lean.Syntax := Lean.Grind.CommSemiring.one_mul._autoParam
public meta def ringMulZero : Lean.Syntax := Lean.Grind.CommSemiring.mul_zero._autoParam
public meta def ringRightDistrib : Lean.Syntax := Lean.Grind.CommSemiring.right_distrib._autoParam

public meta def ringOfNatEqNatCast : Lean.Syntax := Lean.Grind.Semiring.ofNat_eq_natCast._autoParam

public meta def ringNsmulEq : Lean.Syntax := Lean.Grind.Semiring.nsmul_eq_natCast_mul._autoParam

public meta def ringZsmulEq : Lean.Syntax := Lean.Grind.Ring.zsmul_natCast_eq_nsmul._autoParam

public meta def ringIntCastOfNat : Lean.Syntax := Lean.Grind.Ring.intCast_ofNat._autoParam

public meta def ringIntCastNeg : Lean.Syntax := Lean.Grind.Ring.intCast_neg._autoParam

end OmegaChecks.InitCompiler.HostedLexDefault
