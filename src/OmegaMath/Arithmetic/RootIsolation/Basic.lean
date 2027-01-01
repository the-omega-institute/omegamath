/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.PolynomialError.Stream

/-!
Omega original.

Real roots of polynomials with rational coefficients, described by interval sequences, and the
identity `u q + v q' = 1` that holds for some `u` and `v` exactly when no root of `q` is repeated.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open FiniteRatio (zero one)
open CoeffList (hasse)
open RatioInterval (point)
open RatioInterval.Sequence (IsDyadic Overlap)

/-- The derivative of a polynomial with rational coefficients. -/
def derivative (p : List FiniteRatio) : List FiniteRatio := hasse ratios Nat.one p

/-- Polynomials `left` and `right` with `left q + right q' = 1`. -/
structure Separation (q : List FiniteRatio) where
  left : List FiniteRatio
  right : List FiniteRatio
  identity : CoeffList.Same ratios
    (CoeffList.add ratios (CoeffList.mul ratios left q)
      (CoeffList.mul ratios right (derivative q)))
    (CoeffList.C one)

/-- A real root of `p`: an ordered nested sequence of intervals of width at most `2 ^ -k`, for which
every enclosure of the value of `p` contains zero. -/
structure IsRoot (p : List FiniteRatio) (x : Nat → RatioInterval) : Prop where
  isDyadic : IsDyadic x
  zero : Overlap (evaluate p x) (fun _ => point zero)

end Omega.RatioPolynomial
