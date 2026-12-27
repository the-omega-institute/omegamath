/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaInit.Prelude

/-!
Omega original.

The numerator and denominator of a fraction, kept as a pair of natural numbers.
-/

@[expose] public section

namespace Omega.Arithmetic.ContinuedFraction

/-- A numerator and denominator in the continuant recurrence. -/
structure Convergent where
  numerator : Nat
  denominator : Nat

end Omega.Arithmetic.ContinuedFraction
