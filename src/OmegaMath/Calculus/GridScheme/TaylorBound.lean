/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Bounds

/-!
Omega original.

Taylor bounds as a hypothesis on samples: a value at the distance `h` differs from a cubic with
given coefficients by at most a given number.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

/-- The value `y` at the distance `h` differs from the cubic `c₀ + c₁ h + c₂ h² + c₃ h³` by at most
`E`. -/
def TaylorAhead (h E c₀ c₁ c₂ c₃ y : FiniteRatio) : Prop :=
  Le (y.sub (((c₀.add (c₁.mul h)).add (c₂.mul (h.mul h))).add (c₃.mul ((h.mul h).mul h)))).abs E

/-- The values `y` at the distance `h` and `z` at the distance `-h` differ from the values of the
cubic with the coefficients `c₀`, `c₁`, `c₂`, `c₃` by at most `E`. -/
def TaylorPair (h E c₀ c₁ c₂ c₃ y z : FiniteRatio) : Prop :=
  And (TaylorAhead h E c₀ c₁ c₂ c₃ y) (TaylorAhead h.neg E c₀ c₁ c₂ c₃ z)

variable {h E c₀ c₁ c₂ c₃ y z : FiniteRatio}

/-- With Taylor bounds at `h` and `-h` the sum of the two values is `2 c₀ + 2 h² c₂` up to `2 E`.
The odd coefficients cancel. -/
theorem TaylorPair.second (p : TaylorPair h E c₀ c₁ c₂ c₃ y z) :
    Le ((y.add z).sub ((c₀.add c₀).add ((h.mul h).mul (c₂.add c₂)))).abs (E.add E) :=
  abs_le_congr (prove rationalRing rationalRingLaws (.cons y (.cons c₀ (.cons c₁ (.cons h (.cons c₂
      (.cons c₃ (.cons z (Variables.nil rationalRing)))))))) (.add (.sub e0 (.add (.add (.add e1
      (.mul e2 e3)) (.mul e4 (.mul e3 e3))) (.mul e5 (.mul (.mul e3 e3) e3)))) (.sub e6
      (.add (.add (.add e1 (.mul e2 (.neg e3))) (.mul e4 (.mul (.neg e3) (.neg e3)))) (.mul e5
      (.mul (.mul (.neg e3) (.neg e3)) (.neg e3)))))) (.sub (.add e0 e6) (.add (.add e1 e1)
      (.mul (.mul e3 e3) (.add e4 e4)))) rfl) (abs_add_le p.left p.right)

end Omega.GridScheme
