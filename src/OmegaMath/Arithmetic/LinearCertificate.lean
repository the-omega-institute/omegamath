/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Geometry.BargmannGram.Polynomial
public import OmegaMath.Data.Int
import all OmegaInit.Data.Int.Basic
import OmegaInit.Data.Int.Order

/-! Omega original.

Certificates for linear identities and inequalities between integers.

An inequality `a ≤ b` follows from hypotheses once `b - a` has the same normal form as a sum of
expressions known to be nonnegative. The normal forms are compared by evaluation, so a proof
consists of the variables, the two sides and the combination.
-/

noncomputable section
@[expose] public section

namespace Omega.Arithmetic.Linear
open Omega
open Omega.Geometry.BargmannGram.Polynomial (Expr)

/-- Values of the variables with the indices 0 and 1. -/
def values2 (a b : Int) : Nat → Int := Expr.bind a (Expr.bind b (fun _ => Int.zero))

/-- Values of the variables with the indices 0, 1 and 2. -/
def values3 (a b c : Int) : Nat → Int := Expr.bind a (values2 b c)

/-- Values of the variables with the indices 0 to 3. -/
def values4 (a b c d : Int) : Nat → Int := Expr.bind a (values3 b c d)

/-- Values of the variables with the indices 0 to 4. -/
def values5 (a b c d e : Int) : Nat → Int := Expr.bind a (values4 b c d e)

/-- Values of the variables with the indices 0 to 5. -/
def values6 (a b c d e f : Int) : Nat → Int := Expr.bind a (values5 b c d e f)

/-- Two expressions with the same normal form have the same value. -/
theorem eq_of_normal (v : Nat → Int) (a b : Expr) (same : Eq a.normalize b.normalize) :
    Eq (a.eval v) (b.eval v) := Expr.certify v a b same

/-- If the difference `b - a` has the same normal form as a nonnegative combination `c`, then the
value of `a` is at most the value of `b`. -/
theorem le_of_combination (v : Nat → Int) (a b c : Expr)
    (same : Eq (b.sub a).normalize c.normalize) (nonneg : Int.NonNeg (c.eval v)) :
    (a.eval v).le (b.eval v) :=
  Eq.subst (motive := Int.NonNeg) (Expr.certify v (b.sub a) c same).symm nonneg

/-- An equality gives the nonnegative difference needed in a combination. -/
theorem nonneg_of_eq {a b : Int} (h : Eq a b) : Int.NonNeg (b.sub a) := Int.le_of_eq h

/-- A natural multiple of a nonnegative integer is nonnegative. -/
theorem nonneg_times (k : Nat) {a : Int} (h : Int.NonNeg a) :
    Int.NonNeg ((Int.ofNat k).mul a) := Int.nonneg_mul (Int.NonNeg.mk k) h

end Omega.Arithmetic.Linear
