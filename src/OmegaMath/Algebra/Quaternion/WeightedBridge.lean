/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Quaternion.OverRing
public import OmegaMath.Algebra.Quaternion.Weighted

/-!
Omega original.

With both weights equal to one the weighted quaternions are the Hamilton quaternions over the same
commutative ring: the coordinate map carries every operation and the comparison of one to the other.
-/

noncomputable section

@[expose] public section

namespace Omega.WeightedQuat

open Polynomial (Expr exprRing)

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- The Hamilton quaternion with the same four coordinates. -/
def toRing (p : WeightedQuat A) : RingQuaternion A := ⟨p.re, p.im₁, p.im₂, p.im₃⟩

/-- Coordinatewise comparison is the same for both kinds of quaternions. -/
theorem same_iff_equivalent (p q : WeightedQuat A) :
    Iff (Same r p q) (RingQuaternion.Equivalent r p.toRing q.toRing) := Iff.rfl

/-- The coordinate map preserves the unit. -/
theorem toRing_one : Eq (one r).toRing (RingQuaternion.one r) := rfl

/-- The coordinate map preserves conjugates. -/
theorem toRing_conj (p : WeightedQuat A) :
    Eq (conj r p).toRing (RingQuaternion.conj r p.toRing) := rfl

/-- The coordinate map preserves negatives. -/
theorem toRing_neg (p : WeightedQuat A) : Eq (neg r p).toRing (RingQuaternion.neg r p.toRing) := rfl

/-- The coordinate map preserves sums. -/
theorem toRing_add (p q : WeightedQuat A) :
    Eq (add r p q).toRing (RingQuaternion.add r p.toRing q.toRing) := rfl

/-- The coordinate map preserves multiples by a scalar. -/
theorem toRing_scale (k : A) (p : WeightedQuat A) :
    Eq (scale r k p).toRing (RingQuaternion.scale r k p.toRing) := rfl

private def symbols (n : Nat) : WeightedQuat Expr :=
  ⟨.var n, .var (n.add 1), .var (n.add 2), .var (n.add 3)⟩

variable {r} (law : r.Laws)
include law

/-- With both weights equal to one the weighted product is the Hamilton product. -/
theorem toRing_mul (p q : WeightedQuat A) :
    RingQuaternion.Equivalent r (mul r r.one r.one p q).toRing
      (RingQuaternion.mul r p.toRing q.toRing) :=
  RingQuaternion.certify law (RingQuaternion.valuation r p.toRing q.toRing)
    (mul exprRing exprRing.one exprRing.one (symbols 0) (symbols 4)).toRing
    (RingQuaternion.mul exprRing (symbols 0).toRing (symbols 4).toRing) rfl rfl rfl rfl

/-- With both weights equal to one the weighted inner product is the sum of the products of matching
coordinates. -/
theorem inner_eqv_dot (p q : WeightedQuat A) :
    r.eqv (inner r r.one r.one p q) (RingQuaternion.dot r p.toRing q.toRing) :=
  Polynomial.prove r law (RingQuaternion.valuation r p.toRing q.toRing)
    (inner exprRing exprRing.one exprRing.one (symbols 0) (symbols 4))
    (RingQuaternion.dot exprRing (symbols 0).toRing (symbols 4).toRing) rfl

end Omega.WeightedQuat
