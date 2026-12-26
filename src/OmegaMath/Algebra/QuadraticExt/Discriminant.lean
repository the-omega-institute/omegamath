/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.QuadraticExt.Operations

/-!
Omega original.

The discriminant of a quadratic algebra.
-/

noncomputable section

@[expose] public section

namespace Omega.QuadPoly

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- The discriminant `b² + 4c` of the relation `t² = bt + c`. -/
def discriminant (b c : A) : A := r.add (r.square b) (r.mul (r.square r.two) c)

end Omega.QuadPoly
