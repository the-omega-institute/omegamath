module

import all Init.System.IO
import all Init.Control.EState
import Init.Data.List.SplitOn.Basic
public import OmegaChecks.InitCompiler.HostedLexDefault
public import OmegaChecks.InitCompiler.TerminationSyntax
public import OmegaChecks.InitCompiler.SubarraySyntax
public import OmegaChecks.InitCompiler.BinderSyntax
public import OmegaChecks.InitCompiler.ExplicitBinderSyntax
public import OmegaChecks.InitCompiler.ExtraTacticSyntax
public import OmegaChecks.InitCompiler.OperatorSyntax
public import OmegaChecks.InitCompiler.ListLiteralSyntax
public import OmegaChecks.InitCompiler.ArrayPermSyntax
public import OmegaChecks.InitCompiler.PolymorphicRangeSyntax
public import OmegaChecks.InitCompiler.RangeSyntax
public import OmegaChecks.InitCompiler.SimprocSyntax
public import OmegaChecks.InitCompiler.HostedBitVec
public import OmegaChecks.InitCompiler.HostedInterpolation
public import OmegaChecks.Interface.Equations.List
public import OmegaChecks.Interface.Equations.Logic
public import OmegaChecks.InitPort.ReferenceSwap
public import OmegaChecks.InitPort.ReferenceSpecialization
public import OmegaChecks.InitPort.LawfulLoop
public import OmegaChecks.InitInventory.FiniteSliceTypes
public import OmegaChecks.InitInventory.FiniteStringFolds
public import OmegaChecks.InitPort.PatternMatch
public import OmegaChecks.InitPort.LogicalHandle
public import OmegaChecks.InitPort.StateToken
public import OmegaChecks.InitPort.TypeName
public import OmegaChecks.InitPort.FloatFraction
public import OmegaChecks.InitPort.Alternatives.GrindRing
public import OmegaChecks.Interface.Equations.Array
public import OmegaChecks.Interface.Equations.Collect
public import OmegaChecks.Interface.Equations.FilePath
public import OmegaChecks.Interface.Equations.String
public import OmegaChecks.Interface.Equations.Uri
public import OmegaChecks.Interface.Equations.Bitwise
public import OmegaChecks.Interface.Equations.Division
public import OmegaChecks.Interface.Equations.NatFold
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs

/-! Pointwise equations for strict arithmetic algorithms interpreted over official types. -/

namespace OmegaChecks.Interface.Equations

/-- Polling classifies all three runtime task states and preserves the returned world. -/
public theorem IO.hasFinished {α : Type u} (task : Task α) :
    ST.bind (IO.getTaskState task)
      (fun s => ST.pure (s.casesOn (motive := fun _ => Bool) false false true)) =
      _root_.IO.hasFinished task := by
  have branches : (fun s : IO.TaskState => s.casesOn (motive := fun _ => Bool) false false true) =
      (fun s : IO.TaskState => s matches .finished) := by
    funext s
    cases s <;> rfl
  simp only [show ∀ s : IO.TaskState, s.casesOn (motive := fun _ => Bool) false false true =
    (s matches .finished) from congrFun branches]
  rfl

/-- The first action saves state, and only its error branch restores it for the fallback. -/
public theorem EStateM.orElse' {ε σ α δ : Type u} [b : EStateM.Backtrackable δ σ]
    (x₁ x₂ : EStateM ε σ α) (useFirstEx : Bool) :
    (fun s => EStateM.Result.casesOn (x₁ s) EStateM.Result.ok fun e₁ s₁ =>
      EStateM.Result.casesOn (x₂ (b.restore s₁ (b.save s))) EStateM.Result.ok fun e₂ s₂ =>
        EStateM.Result.error (Bool.casesOn useFirstEx e₂ e₁) s₂) =
      _root_.EStateM.orElse' x₁ x₂ useFirstEx := by
  funext s
  unfold _root_.EStateM.orElse'
  cases h₁ : x₁ s with
  | ok => rfl
  | error e₁ s₁ =>
    dsimp only
    cases h₂ : x₂ (b.restore s₁ (b.save s)) with
    | ok => rfl
    | error => cases useFirstEx <;> rfl

open Lean.Grind Lean.Grind.CommRing in
public theorem Lean.Grind.CommRing.Expr.denoteSAsRing {α : Type u} [Lean.Grind.Semiring α]
    (ctx : Context α) (e : Expr) :
    OmegaChecks.InitPort.Alternatives.Lean.Grind.CommRing.Expr.denoteSAsRing ctx e =
      e.denoteSAsRing ctx :=
  (OmegaChecks.InitPort.Alternatives.Lean.Grind.CommRing.Expr.denoteAsRing_eq ctx e).trans
    (e.denoteAsRing_eq ctx).symm

public theorem List.splitOnPTR {α : Type u} (p : α → Bool) (xs : List α) :
    xs.splitOnP p = _root_.List.splitOnPTR p xs :=
  congrFun (congrFun (congrFun _root_.List.splitOnP_eq_splitOnPTR α) p) xs

@[expose] public def pair (n : Nat) : Bool → Nat :=
  Nat.rec (motive := fun _ => Bool → Nat) (Bool.rec 0 1)
    (fun _ p => Bool.rec (p true) (p true + p false)) n

public theorem Nat.fib (n : Nat) : pair n false = n.fib := by
  suffices h : pair n false = n.fib ∧ pair n true = n.succ.fib from h.1
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change pair n true + pair n false = n.succ.succ.fib
    rw [ih.1, ih.2, _root_.Nat.fib_add_two, _root_.Nat.add_comm]

@[expose] public def pascal (n k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (Nat.rec 1 (fun _ _ => 0))
    (fun _ previous => Nat.rec 1 (fun j _ => previous j + previous j.succ)) n k

public theorem Nat.choose (n k : Nat) : pascal n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change pascal n k + pascal n k.succ = n.succ.choose k.succ
      rw [ih, ih, _root_.Nat.choose_succ_succ]

public theorem Nat.add (a b : Nat) :
    Nat.rec a (fun _ r => Nat.succ r) b = a + b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg Nat.succ ih

public theorem Nat.pow (m n : Nat) :
    Nat.rec 1 (fun _ p => _root_.Nat.mul p m) n = _root_.Nat.pow m n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun p => _root_.Nat.mul p m) ih

public theorem Nat.le (a b : Nat) :
    Nat.rec (motive := fun _ => Nat → Prop) (fun _ => True)
      (fun _ smaller n => Nat.rec (motive := fun _ => Prop) False (fun k _ => smaller k) n) a b
      = (a ≤ b) := by
  apply propext
  induction a generalizing b with
  | zero => exact ⟨fun _ => Nat.zero_le b, fun _ => True.intro⟩
  | succ a ih =>
    cases b with
    | zero => exact ⟨False.elim, Nat.not_succ_le_zero _⟩
    | succ b => exact (ih b).trans Nat.succ_le_succ_iff.symm

/-- Recursively cancel common successors before constructing the signed difference. -/
@[expose] public def difference (m n : Nat) : Int :=
  Nat.rec (motive := fun _ => Nat → Int) Int.negOfNat
    (fun a diff b => Nat.rec (Int.ofNat a.succ) (fun k _ => diff k) b) m n

public theorem Int.subNatNat (m n : Nat) : difference m n = _root_.Int.subNatNat m n := by
  induction m generalizing n with
  | zero => cases n <;> simp [difference, _root_.Int.negOfNat, _root_.Int.subNatNat]
  | succ m ih =>
    cases n with
    | zero => simp [difference, _root_.Int.subNatNat]
    | succ n => simpa [difference, _root_.Int.subNatNat] using ih n

/-- The divisor characterization computes the pinned prime predicate at every input. -/
public theorem Nat.Prime (p : Nat) :
    (2 ≤ p ∧ ∀ m, (∃ k, p = m * k) → m = 1 ∨ m = p) = _root_.Nat.Prime p :=
  propext _root_.Nat.prime_def.symm

public theorem Ordering.«then» (a b : Ordering) :
    _root_.Ordering.rec a b a a = a.then b := by
  cases a <;> rfl

public theorem Ordering.isEq (o : Ordering) :
    _root_.Ordering.rec false true false o = o.isEq := by
  cases o <;> rfl

public theorem Ordering.isNe (o : Ordering) :
    _root_.Ordering.rec true false true o = o.isNe := by
  cases o <;> rfl

public theorem Ordering.isLE (o : Ordering) :
    _root_.Ordering.rec true true false o = o.isLE := by
  cases o <;> rfl

public theorem Ordering.isLT (o : Ordering) :
    _root_.Ordering.rec true false false o = o.isLT := by
  cases o <;> rfl

public theorem Ordering.isGT (o : Ordering) :
    _root_.Ordering.rec false false true o = o.isGT := by
  cases o <;> rfl

public theorem Ordering.isGE (o : Ordering) :
    _root_.Ordering.rec false true true o = o.isGE := by
  cases o <;> rfl

public theorem Nat.beq (a b : Nat) :
    Nat.rec (motive := fun _ => Nat → Bool) (Nat.rec true (fun _ _ => false))
      (fun _ smaller => Nat.rec false (fun k _ => smaller k)) a b = _root_.Nat.beq a b := by
  induction a generalizing b with
  | zero => cases b <;> rfl
  | succ a ih => cases b with
    | zero => rfl
    | succ b => exact ih b

public theorem Nat.ble (a b : Nat) :
    Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
      (fun _ smaller => Nat.rec false (fun k _ => smaller k)) a b = _root_.Nat.ble a b := by
  induction a generalizing b with
  | zero => cases b <;> rfl
  | succ a ih => cases b with
    | zero => rfl
    | succ b => exact ih b

end OmegaChecks.Interface.Equations
