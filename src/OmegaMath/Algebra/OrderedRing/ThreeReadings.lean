/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude


public import OmegaMath.Algebra.OrderedRing.Certificate

/-!
Omega original.

Attainable differences between two nonnegative readings of a normalized three-point Gram form.
-/

noncomputable section

@[expose] public section

namespace Omega.OrderedRingOps

open Omega.Polynomial

variable {A : Type} {relation : A → A → Prop} {o : OrderedRingOps A relation}

/-- The normalized three-point Gram form `x² + y² + z² + 2 (r x y + a x z + b y z)`. -/
def threePointForm (R : CommRingOps A relation) (r a b x y z : A) : A :=
  R.add (R.add (R.add (R.square x) (R.square y)) (R.square z))
    (R.mul R.two (R.add (R.add (R.mul (R.mul r x) y) (R.mul (R.mul a x) z)) (R.mul (R.mul b y) z)))

private def threeExpr (r a b x y z : Expr) : Expr :=
  ((x.square.add y.square).add z.square).add
    (Expr.two.mul ((((r.mul x).mul y).add ((a.mul x).mul z)).add ((b.mul y).mul z)))

/-- In a linearly ordered commutative ring, two nonnegative readings `a` and `b` with `a - b = d`
that make `x² + y² + z² + 2 (r x y + a x z + b y z)` nonnegative everywhere exist exactly when
`r² + d² ≤ 1`. -/
theorem exists_nonnegative_readings_iff (law : o.Laws) (r d : A) :
    Iff (Exists fun a : A => Exists fun b : A =>
        And (o.le o.ring.zero a) (And (o.le o.ring.zero b) (And (o.ring.eqv (o.ring.sub a b) d)
          (∀ x y z, o.le o.ring.zero (threePointForm o.ring r a b x y z)))))
      (o.le (o.ring.add (o.ring.square r) (o.ring.square d)) o.ring.one) :=
  let R := law.ring
  Iff.intro
    (fun ⟨a, b, ha, hb, gap, gram⟩ =>
      let vars := Variables.cons r (.cons a (.cons b (.nil o.ring)))
      let g := e1.sub e2
      have nonnegA : o.NonnegAt vars e1 := ha
      have nonnegB : o.NonnegAt vars e2 := hb
      have test : ∀ x y z : Expr, o.NonnegAt vars (threeExpr e0 e1 e2 x y z) := fun x y z =>
        gram (Polynomial.eval o.ring vars x) (Polynomial.eval o.ring vars y)
          (Polynomial.eval o.ring vars z)
      have below : o.NonnegAt vars (Expr.one.sub e0) :=
        law.nonnegAt_cancel law.posAt_two
          (law.nonnegAt_of (test .one Expr.one.neg .zero) Omega.rfl)
      have slack : o.NonnegAt vars (Expr.one.sub (e0.square.add g.square)) :=
        (law.nonnegAt_or_neg g).elim
          (fun h => law.nonnegAt_of (law.nonnegAt_add (test .one e0.neg g.neg)
            (law.nonnegAt_mul (law.nonnegAt_of_pos law.posAt_two)
              (law.nonnegAt_mul (law.nonnegAt_mul below nonnegB) h))) Omega.rfl)
          (fun h => law.nonnegAt_of (law.nonnegAt_add (test e0.neg .one g)
            (law.nonnegAt_mul (law.nonnegAt_of_pos law.posAt_two)
              (law.nonnegAt_mul (law.nonnegAt_mul below nonnegA) h))) Omega.rfl)
      law.le_congr (R.add_congr (R.refl _) (R.mul_congr gap gap)) (R.refl _)
        (law.sub_nonneg_iff.mp slack))
    (fun bound =>
      have witness : ∀ x y z : A,
          let vars := Variables.cons r (.cons d (.cons x (.cons y (.cons z (.nil o.ring)))))
          And (o.NonnegAt vars (threeExpr e0 e1 .zero e2 e3 e4))
            (o.NonnegAt vars (threeExpr e0 .zero e1.neg e2 e3 e4)) := fun x y z =>
        let vars := Variables.cons r (.cons d (.cons x (.cons y (.cons z (.nil o.ring)))))
        have slack : o.NonnegAt vars (Expr.one.sub (e0.square.add e1.square)) :=
          law.sub_nonneg_iff.mpr bound
        And.intro
          (law.nonnegAt_of (law.nonnegAt_add
            (law.nonnegAt_add (law.nonnegAt_square (e3.add (e0.mul e2)))
              (law.nonnegAt_square (e4.add (e1.mul e2))))
            (law.nonnegAt_mul slack (law.nonnegAt_square e2))) Omega.rfl)
          (law.nonnegAt_of (law.nonnegAt_add
            (law.nonnegAt_add (law.nonnegAt_square (e2.add (e0.mul e3)))
              (law.nonnegAt_square (e4.sub (e1.mul e3))))
            (law.nonnegAt_mul slack (law.nonnegAt_square e3))) Omega.rfl)
      (law.le_total o.ring.zero d).elim
        (fun h => Exists.intro d (Exists.intro o.ring.zero (And.intro h (And.intro (law.le_refl _)
          (And.intro (R.trans (R.add_congr (R.refl d) R.neg_zero) (R.add_zero d))
            (fun x y z => (witness x y z).left))))))
        (fun h => Exists.intro o.ring.zero (Exists.intro (o.ring.neg d)
          (And.intro (law.le_refl _) (And.intro (law.neg_nonneg h)
            (And.intro (R.trans (R.zero_add _) (R.neg_neg d))
              (fun x y z => (witness x y z).right)))))))

end Omega.OrderedRingOps
