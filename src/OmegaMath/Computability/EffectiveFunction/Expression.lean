/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Calculus.Functions.Elementary.Logarithm
public import OmegaMath.Computability.EffectiveFunction.Integral
public import OmegaMath.Computability.EffectiveFunction.PowerSeries

/-!
Omega original.

Expressions in effective functions are effective. If all functions of a library are effective on the
intervals that pass their tests, every expression over the library has an effective value on every
rational interval and at every level of refinement, and so have its symbolic derivatives. Where a
test fails, the value uses the constant zero for the function. This covers the expressions in
`1 / x`, `√x`, `exp`, `sin`, `cos` and `log`.
-/

noncomputable section

@[expose] public section

namespace Omega.Elementary

open Computability
open Integral (StreamExtension)

/-- Every function of the library is effective on every interval that passes its test. -/
def Library.Effective (C : (Nat → Nat) → Prop) (L : Library) : Prop :=
  ∀ s E (t : Eq (L.test s E) Bool.true), (L.extension s E t).Effective C

section

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
include h

/-- A function that is replaced by the constant zero where a test fails is effective if it is
effective where the test passes. -/
theorem effective_guarded {E : RatioInterval} (b : Bool)
    {f : Eq b Bool.true → StreamExtension E} (hf : ∀ t, (f t).Effective C) :
    (guarded b f).Effective C :=
  Bool.rec (motive := fun b => ∀ f : Eq b Bool.true → StreamExtension E,
      (∀ t, (f t).Effective C) → (guarded b f).Effective C)
    (fun _ _ => StreamExtension.effective_constant h E _) (fun _ hf => hf rfl) b f hf

/-- **Expressions.** The value of every expression over a library of effective functions is
effective, on every rational interval and at every level of refinement. This is the computed value:
where the argument of a function fails its test, the constant zero stands for this function. -/
theorem Library.effective_value {L : Library} (hL : L.Effective C) (k : Nat) (D : RatioInterval)
    (e : Expression L.Symbol) : (L.value k D e).Effective C :=
  Expression.rec (motive := fun e => (L.value k D e).Effective C)
    (fun c => StreamExtension.effective_constant h D c) (StreamExtension.effective_identity h D)
    (fun _ _ ha hb => ha.add h hb) (fun _ _ ha hb => ha.mul h hb) (fun _ ha => ha.neg h)
    (fun _ _ hq => effective_guarded h _ (fun t => hq.compose h (hL _ _ t) _)) e

/-- **Derivatives of expressions.** All iterated symbolic derivatives of an expression over a
library of effective functions are effective. -/
theorem Library.effective_iterated {L : Library} (hL : L.Effective C) (k n : Nat)
    (D : RatioInterval) (e : Expression L.Symbol) :
    (L.value k D (L.iterated e n)).Effective C := L.effective_value h hL k D _

/-- **The standard library.** The functions `1 / x`, `√x`, `exp`, `sin` and `cos` of the standard
library are effective. -/
theorem effective_standard : standard.Effective C := fun s =>
  StandardSymbol.rec (motive := fun s => ∀ E (t : Eq (standard.test s E) Bool.true),
      (standard.extension s E t).Effective C)
    (fun E t => StreamExtension.effective_reciprocal h E (avoidsZero_iff.mp t))
    (fun E t => StreamExtension.effective_sqrt h E
      (FiniteRatio.le_of_lt (isPositive_iff.mp t).left))
    (fun E _ => PowerSeries.effective_exp h E) (fun E _ => PowerSeries.effective_sin h E)
    (fun E _ => PowerSeries.effective_cos h E) s

omit h in
/-- **A further function.** A library of effective functions stays one when an effective function is
added to it. -/
theorem Library.Effective.adjoin {L : Library} (hL : L.Effective C) {N : L.Entry}
    (hN : ∀ E (t : Eq (N.test E) Bool.true), (N.extension E t).Effective C) :
    (L.adjoin N).Effective C := fun s =>
  Option.rec (motive := fun s => ∀ E (t : Eq ((L.adjoin N).test s E) Bool.true),
      ((L.adjoin N).extension s E t).Effective C) hN (fun s => hL s) s

/-- The standard library with the logarithm consists of effective functions. -/
theorem effective_standardWithLog : standardWithLog.Effective C :=
  (effective_standard h).adjoin (fun E t => Logarithm.effective_log h E (isPositive_iff.mp t).left)

end

end Omega.Elementary
