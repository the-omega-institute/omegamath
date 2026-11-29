module
prelude
public import Init.Tactics

/-! The hosted elaborator reads default tactics as values of its native syntax type. -/

namespace OmegaChecks.InitCompiler.HostedLexDefault

private def comparator (x : Bool := by exact fun a b => @Decidable.decide (_root_.Omega.LT.lt a b) _) :=
  x

/-- The Boolean comparison uses the strict order and the decision procedure at the call site. -/
public meta def tactic : Lean.Syntax := comparator._auto_1

private def leComparator (x : Bool := by exact fun a b => @Decidable.decide (_root_.Omega.LE.le a b) _) := x

public meta def leTactic : Lean.Syntax := leComparator._auto_1

private def reflexiveArgument (x : Bool := by exact _root_.rfl) := x

/-- Reflexivity of the strict equality type used in bitwise default arguments. -/
public meta def reflexivity : Lean.Syntax := reflexiveArgument._auto_1

private def orderDefaults
    (a : Bool := by exact _root_.Omega.inferInstance)
    (b : Bool := by exact LawfulOrderInf.le_min_iff)
    (c : Bool := by exact MinEqOr.min_eq_or)
    (d : Bool := by exact MaxEqOr.max_eq_or) := (a, b, c, d)

public meta def inferOrderInstance : Lean.Syntax := orderDefaults._auto_1
public meta def orderInfLaw : Lean.Syntax := orderDefaults._auto_3
public meta def minEqOr : Lean.Syntax := orderDefaults._auto_5
public meta def maxEqOr : Lean.Syntax := orderDefaults._auto_7

private def arrayBound (proof : Bool := by
    first | assumption | get_elem_tactic | exact _root_.Omega.of_decide_eq_true _root_.rfl) := proof

public meta def arrayIndex : Lean.Syntax := arrayBound._auto_1

private def partitionBound (proof : Bool := by
    first
    | assumption
    | exact _root_.Omega.Nat.zero_le _
    | exact _root_.Omega.Nat.le_refl _
    | exact _root_.Omega.Nat.zero_lt_of_lt (by assumption)
    | exact _root_.Omega.Nat.lt_of_le_of_lt (by first | assumption | exact _root_.Omega.Nat.zero_le _) (by assumption)
    | exact _root_.Omega.Nat.le_trans (by assumption) (by assumption)
    | exact _root_.Omega.Nat.lt_trans (by assumption) (by assumption)
    | exact _root_.Omega.Nat.le_of_lt (by assumption)
    | exact _root_.Omega.of_decide_eq_true _root_.rfl) := proof

public meta def partitionIndex : Lean.Syntax := partitionBound._auto_1

private def decidedBound (proof : Bool := by
    exact _root_.Omega.of_decide_eq_true _root_.rfl) := proof

public meta def formatBound : Lean.Syntax := decidedBound._auto_1

private def reflexiveField (x : Bool := by exact fun _ => _root_.rfl) := x
private def reflexivePair (x : Bool := by exact fun _ _ => _root_.rfl) := x
private def oneMulField (x : Bool := by exact fun a => _root_.Eq.trans (mul_comm _ a) (mul_one a)) := x
private def mulZeroField (x : Bool := by exact fun a => _root_.Eq.trans (mul_comm a _) (zero_mul a)) := x
private def rightDistribField (x : Bool := by
    exact fun a b c => _root_.Eq.trans (mul_comm _ c) (_root_.Eq.trans (left_distrib c a b)
      (_root_.Omega.congr (_root_.Omega.congrArg _root_.HAdd.hAdd (mul_comm c a)) (mul_comm c b)))) := x

public meta def ringUnary : Lean.Syntax := reflexiveField._auto_1
public meta def ringBinary : Lean.Syntax := reflexivePair._auto_1
public meta def ringOneMul : Lean.Syntax := oneMulField._auto_1
public meta def ringMulZero : Lean.Syntax := mulZeroField._auto_1
public meta def ringRightDistrib : Lean.Syntax := rightDistribField._auto_1

end OmegaChecks.InitCompiler.HostedLexDefault
