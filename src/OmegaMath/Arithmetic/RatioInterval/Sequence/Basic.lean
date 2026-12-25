/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Basic

/-!
Omega original.

Sequences of intervals of exact ratios: the operations index by index, and the relations and
bounds that hold at every index.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence

open FiniteRatio (Le Lt zero)

/-- The sequence all of whose intervals are `[c, c]`. -/
def const (c : FiniteRatio) : Nat → RatioInterval := fun _ => point c

/-- Sums, index by index. -/
def add (I J : Nat → RatioInterval) : Nat → RatioInterval := fun k => (I k).add (J k)

/-- Reflected intervals, index by index. -/
def neg (I : Nat → RatioInterval) : Nat → RatioInterval := fun k => (I k).neg

/-- Products, index by index. -/
def mul (I J : Nat → RatioInterval) : Nat → RatioInterval := fun k => (I k).mul (J k)

/-- Inverted intervals, index by index. -/
def inv (I : Nat → RatioInterval) : Nat → RatioInterval := fun k => (I k).inv

/-- The two sequences have equal endpoints at every index, as ratios. -/
def Same (I J : Nat → RatioInterval) : Prop := ∀ k, RatioInterval.Same (I k) (J k)

/-- The two sequences overlap at every index. -/
def Overlap (I J : Nat → RatioInterval) : Prop := ∀ k, RatioInterval.Overlap (I k) (J k)

/-- Every interval has its endpoints in order. -/
def Ordered (I : Nat → RatioInterval) : Prop := ∀ k, RatioInterval.Ordered (I k)

/-- Later intervals lie inside earlier ones, in the sense of `Inside`. -/
def Nested (I : Nat → RatioInterval) : Prop := ∀ k m, Nat.le k m → Inside (I m) (I k)

/-- Every ratio strictly below a lower endpoint, or strictly above an upper endpoint, stays so from
some index on. -/
def Keeps (I : Nat → RatioInterval) : Prop := ∀ k x, And
  (Not (Le (I k).lower x) → Exists (fun N => ∀ m, Nat.le N m → Not (Le (I m).lower x)))
  (Not (Le x (I k).upper) → Exists (fun N => ∀ m, Nat.le N m → Not (Le x (I m).upper)))

/-- At every index both endpoints are positive or both are negative. -/
def AvoidsZero (I : Nat → RatioInterval) : Prop := ∀ k, RatioInterval.AvoidsZero (I k)

/-- From index `μ ε` on, the width is at most `ε` in absolute value. -/
def Modulus (μ : FiniteRatio → Nat) (I : Nat → RatioInterval) : Prop :=
  ∀ ε, Lt zero ε → ∀ k, Nat.le (μ ε) k → Le (I k).width.abs ε

end Omega.RatioInterval.Sequence
