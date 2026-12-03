/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

-/
module
prelude
public import OmegaMath.Matrix.LagrangeSchur.Gram
public import OmegaMath.Algebra.QuadraticExt.Basic

/-!
Omega original.

Complex Lagrange identities and exact rational Cauchy–Schwarz on finite sequences.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.ComplexGram

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)
variable (law : r.Laws)

abbrev ComplexScalar := QuadPoly A r.zero (r.neg r.one)
abbrev ComplexPair := CoordinatePair (ComplexScalar r)

/-- Explicit sum of two scalar squares; no order or field hypothesis is needed. -/
def normSq (z : ComplexScalar r) : A :=
  r.add (r.square z.scalar) (r.square z.linear)

/-- Real coordinate of conjugate(u) times v. -/
def hermitianRe (p : ComplexPair r) : A :=
  r.add (r.mul p.u.scalar p.v.scalar) (r.mul p.u.linear p.v.linear)

/-- Imaginary coordinate of conjugate(u) times v. -/
def hermitianIm (p : ComplexPair r) : A :=
  r.sub (r.mul p.u.scalar p.v.linear) (r.mul p.u.linear p.v.scalar)

def sumU2 (xs : Sequence (ComplexPair r)) : A :=
  xs.sum r.zero r.add (fun p => normSq r p.u)

def sumV2 (xs : Sequence (ComplexPair r)) : A :=
  xs.sum r.zero r.add (fun p => normSq r p.v)

def sumRe (xs : Sequence (ComplexPair r)) : A :=
  xs.sum r.zero r.add (hermitianRe r)

def sumIm (xs : Sequence (ComplexPair r)) : A :=
  xs.sum r.zero r.add (hermitianIm r)

private def gramValue (a b c d : A) : A :=
  r.sub (r.mul a b) (r.add (r.square c) (r.square d))

def gramDet (xs : Sequence (ComplexPair r)) : A :=
  r.sub (r.mul (sumU2 r xs) (sumV2 r xs))
    (r.add (r.square (sumRe r xs)) (r.square (sumIm r xs)))

/-- Real coordinate of u_p v_q - u_q v_p. -/
def minorRe (p q : ComplexPair r) : A :=
  r.sub
    (r.sub (r.mul p.u.scalar q.v.scalar) (r.mul p.u.linear q.v.linear))
    (r.sub (r.mul q.u.scalar p.v.scalar) (r.mul q.u.linear p.v.linear))

/-- Imaginary coordinate of u_p v_q - u_q v_p. -/
def minorIm (p q : ComplexPair r) : A :=
  r.sub
    (r.add (r.mul p.u.scalar q.v.linear) (r.mul p.u.linear q.v.scalar))
    (r.add (r.mul q.u.scalar p.v.linear) (r.mul q.u.linear p.v.scalar))

def minorNormSq (p q : ComplexPair r) : A :=
  r.add (r.square (minorRe r p q)) (r.square (minorIm r p q))

def minorSquares (xs : Sequence (ComplexPair r)) : A :=
  xs.sumPairs r.zero r.add (minorNormSq r)

private def dot (a b x y : A) : A := r.add (r.mul a x) (r.mul b y)

private def rowValue (alpha beta gamma delta a b c d : A) : A :=
  r.sub (dot r alpha beta b a) (r.mul r.two (dot r gamma delta c d))

private def row (p : ComplexPair r) (a b c d : A) : A :=
  rowValue r (normSq r p.u) (normSq r p.v) (hermitianRe r p) (hermitianIm r p) a b c d

open Polynomial

private def normExpr (x y : Expr) : Expr := .add x.square y.square
private def realExpr (x y z t : Expr) : Expr := .add (.mul x z) (.mul y t)
private def imagExpr (x y z t : Expr) : Expr := .sub (.mul x t) (.mul y z)
private def dotExpr (a b x y : Expr) : Expr := .add (.mul a x) (.mul b y)
private def rowExpr (alpha beta gamma delta a b c d : Expr) : Expr :=
  .sub (dotExpr alpha beta b a) (.mul .two (dotExpr gamma delta c d))
private def gramExpr (a b c d : Expr) : Expr := .sub (.mul a b) (.add c.square d.square)
private def minorRealExpr (a b c d e f g h : Expr) : Expr :=
  .sub (.sub (.mul a g) (.mul b h)) (.sub (.mul e c) (.mul f d))
private def minorImagExpr (a b c d e f g h : Expr) : Expr :=
  .sub (.add (.mul a h) (.mul b g)) (.add (.mul e d) (.mul f c))

include law

private theorem row_zero (p : ComplexPair r) :
    r.eqv (row r p r.zero r.zero r.zero r.zero) r.zero :=
  let vars := Variables.cons (normSq r p.u) (.cons (normSq r p.v)
    (.cons (hermitianRe r p) (.cons (hermitianIm r p) (Variables.nil r))))
  prove r law vars (rowExpr e0 e1 e2 e3 .zero .zero .zero .zero) .zero rfl

/-- Eight variables: p.u.re, p.u.im, p.v.re, p.v.im, q.u.re, q.u.im, q.v.re, q.v.im. -/
private theorem row_at (p q : ComplexPair r) :
    r.eqv (minorNormSq r p q)
      (row r p (normSq r q.u) (normSq r q.v) (hermitianRe r q) (hermitianIm r q)) :=
  let vars := Variables.cons p.u.scalar (.cons p.u.linear (.cons p.v.scalar
    (.cons p.v.linear (.cons q.u.scalar (.cons q.u.linear
      (.cons q.v.scalar (.cons q.v.linear (Variables.nil r))))))))
  let lhs := Expr.add (minorRealExpr e0 e1 e2 e3 e4 e5 e6 e7).square
    (minorImagExpr e0 e1 e2 e3 e4 e5 e6 e7).square
  let rhs := rowExpr (normExpr e0 e1) (normExpr e2 e3) (realExpr e0 e1 e2 e3)
    (imagExpr e0 e1 e2 e3) (normExpr e4 e5) (normExpr e6 e7)
    (realExpr e4 e5 e6 e7) (imagExpr e4 e5 e6 e7)
  prove r law vars lhs rhs rfl

/-- Six-variable bilinearity certificate, avoiding a twelve-variable row expansion. -/
private theorem dot_add (a b x y z t : A) :
    r.eqv (dot r a b (r.add x z) (r.add y t))
      (r.add (dot r a b x y) (dot r a b z t)) :=
  let vars := Variables.cons a (.cons b (.cons x (.cons y (.cons z
    (.cons t (Variables.nil r))))))
  prove r law vars (dotExpr e0 e1 (.add e2 e4) (.add e3 e5))
    (.add (dotExpr e0 e1 e2 e3) (dotExpr e0 e1 e4 e5)) rfl

private theorem sub_two_add (a b c d : A) :
    r.eqv (r.sub (r.add a b) (r.mul r.two (r.add c d)))
      (r.add (r.sub a (r.mul r.two c)) (r.sub b (r.mul r.two d))) :=
  let vars := Variables.cons a (.cons b (.cons c (.cons d (Variables.nil r))))
  prove r law vars (.sub (.add e0 e1) (.mul .two (.add e2 e3)))
    (.add (.sub e0 (.mul .two e2)) (.sub e1 (.mul .two e3))) rfl

private theorem row_add (p : ComplexPair r) (a b c d e f g h : A) :
    r.eqv (row r p (r.add a e) (r.add b f) (r.add c g) (r.add d h))
      (r.add (row r p a b c d) (row r p e f g h)) :=
  law.trans
    (law.sub_congr (dot_add r law (normSq r p.u) (normSq r p.v) b a f e)
      (law.mul_congr (law.refl r.two)
        (dot_add r law (hermitianRe r p) (hermitianIm r p) c d g h)))
    (sub_two_add r law (dot r (normSq r p.u) (normSq r p.v) b a)
      (dot r (normSq r p.u) (normSq r p.v) f e)
      (dot r (hermitianRe r p) (hermitianIm r p) c d)
      (dot r (hermitianRe r p) (hermitianIm r p) g h))

private theorem row_sum (p : ComplexPair r) (xs : Sequence (ComplexPair r)) :
    r.eqv (xs.sum r.zero r.add (minorNormSq r p))
      (row r p (sumU2 r xs) (sumV2 r xs) (sumRe r xs) (sumIm r xs)) :=
  Sequence.rec (motive := fun xs =>
    r.eqv (xs.sum r.zero r.add (minorNormSq r p))
      (row r p (sumU2 r xs) (sumV2 r xs) (sumRe r xs) (sumIm r xs)))
    (law.symm (row_zero r law p))
    (fun qAt tail ih =>
      let q := qAt .false
      law.trans (law.add_congr (row_at r law p q) ih)
        (law.symm (row_add r law p (normSq r q.u) (normSq r q.v)
          (hermitianRe r q) (hermitianIm r q)
          (sumU2 r tail) (sumV2 r tail) (sumRe r tail) (sumIm r tail)))) xs

/-- Four variables: u.re, u.im, v.re, v.im. -/
private theorem single_zero (p : ComplexPair r) :
    r.eqv (gramValue r (normSq r p.u) (normSq r p.v)
      (hermitianRe r p) (hermitianIm r p)) r.zero :=
  let vars := Variables.cons p.u.scalar (.cons p.u.linear
    (.cons p.v.scalar (.cons p.v.linear (Variables.nil r))))
  prove r law vars (gramExpr (normExpr e0 e1) (normExpr e2 e3)
    (realExpr e0 e1 e2 e3) (imagExpr e0 e1 e2 e3)) .zero rfl

/-- Eight abstract coefficients: alpha,beta,gamma,delta,a,b,c,d; degree only two. -/
private theorem gram_step (alpha beta gamma delta a b c d : A) :
    r.eqv (gramValue r (r.add alpha a) (r.add beta b)
      (r.add gamma c) (r.add delta d))
      (r.add (rowValue r alpha beta gamma delta a b c d)
        (r.add (gramValue r alpha beta gamma delta) (gramValue r a b c d))) :=
  let vars := Variables.cons alpha (.cons beta (.cons gamma (.cons delta
    (.cons a (.cons b (.cons c (.cons d (Variables.nil r))))))))
  let lhs := gramExpr (.add e0 e4) (.add e1 e5) (.add e2 e6) (.add e3 e7)
  let rhs := Expr.add (rowExpr e0 e1 e2 e3 e4 e5 e6 e7)
    (.add (gramExpr e0 e1 e2 e3) (gramExpr e4 e5 e6 e7))
  prove r law vars lhs rhs rfl

private theorem gram_cons (pAt : Bool → ComplexPair r) (xs : Sequence (ComplexPair r)) :
    r.eqv (gramDet r (.consFn pAt xs))
      (r.add (row r (pAt .false) (sumU2 r xs) (sumV2 r xs) (sumRe r xs) (sumIm r xs))
        (gramDet r xs)) :=
  let p := pAt .false
  law.trans (gram_step r law (normSq r p.u) (normSq r p.v)
    (hermitianRe r p) (hermitianIm r p)
    (sumU2 r xs) (sumV2 r xs) (sumRe r xs) (sumIm r xs))
    (law.trans
      (law.add_congr (law.refl (row r p (sumU2 r xs) (sumV2 r xs) (sumRe r xs) (sumIm r xs)))
        (law.add_congr (single_zero r law p) (law.refl (gramDet r xs))))
      (law.add_congr (law.refl (row r p (sumU2 r xs) (sumV2 r xs) (sumRe r xs) (sumIm r xs)))
        (law.zero_add (gramDet r xs))))

/-- Complex Lagrange identity on every finite sequence, with position pairs i < j. -/
theorem lagrange_gram (xs : Sequence (ComplexPair r)) :
    r.eqv (gramDet r xs) (minorSquares r xs) :=
  Sequence.rec (motive := fun xs => r.eqv (gramDet r xs) (minorSquares r xs))
    (prove r law (Variables.nil r)
      (gramExpr .zero .zero .zero .zero) .zero rfl)
    (fun p tail ih => law.trans (gram_cons r law p tail)
      (law.add_congr (law.symm (row_sum r law (p .false) tail)) ih)) xs

omit law

/-- Rational complex Cauchy--Schwarz, stated entirely in exact scalar coordinates. -/
theorem rational_cauchy_schwarz (xs : Sequence (ComplexPair rationalRing)) :
    (rationalRing.add (rationalRing.square (sumRe rationalRing xs))
      (rationalRing.square (sumIm rationalRing xs))).Le
      (rationalRing.mul (sumU2 rationalRing xs) (sumV2 rationalRing xs)) :=
  let a := rationalRing.add (rationalRing.square (sumRe rationalRing xs))
    (rationalRing.square (sumIm rationalRing xs))
  let b := rationalRing.mul (sumU2 rationalRing xs) (sumV2 rationalRing xs)
  let d := minorSquares rationalRing xs
  have nonneg : RatioNonneg d :=
    Sequence.sum_pairs_closed rationalRing RatioNonneg (Int.NonNeg.mk Nat.zero) ratio_nonneg_add
      (minorNormSq rationalRing)
      (fun p q => ratio_nonneg_add _ _ (ratio_nonneg_square (minorRe rationalRing p q))
        (ratio_nonneg_square (minorIm rationalRing p q))) xs
  ratio_le_of_gap a b d (lagrange_gram rationalRing rationalRingLaws xs) nonneg


include law

/-- The quadratic-algebra norm is the sum of two scalar squares. -/
theorem norm_eq_normSq (z : ComplexScalar r) :
    r.eqv (QuadPoly.norm r z) (normSq r z) :=
  let vars := Variables.cons z.scalar (.cons z.linear (Variables.nil r))
  prove r law vars
    (.sub (.add e0.square (.mul .zero (.mul e0 e1))) (.mul (.neg .one) e1.square))
    (normExpr e0 e1) rfl

/-- The normalized Hermitian real coordinate agrees with the actual product. -/
theorem hermitianRe_eq (p : ComplexPair r) :
    r.eqv (QuadPoly.mul r (QuadPoly.conj r p.u) p.v).scalar (hermitianRe r p) :=
  let vars := Variables.cons p.u.scalar (.cons p.u.linear
    (.cons p.v.scalar (.cons p.v.linear (Variables.nil r))))
  prove r law vars
    (.add (.mul (.add e0 (.mul .zero e1)) e2) (.mul (.neg .one) (.mul (.neg e1) e3)))
    (realExpr e0 e1 e2 e3) rfl

/-- The normalized Hermitian imaginary coordinate agrees with the actual product. -/
theorem hermitianIm_eq (p : ComplexPair r) :
    r.eqv (QuadPoly.mul r (QuadPoly.conj r p.u) p.v).linear (hermitianIm r p) :=
  let vars := Variables.cons p.u.scalar (.cons p.u.linear
    (.cons p.v.scalar (.cons p.v.linear (Variables.nil r))))
  prove r law vars
    (.add (.add (.mul (.add e0 (.mul .zero e1)) e3) (.mul (.neg e1) e2))
      (.mul .zero (.mul (.neg e1) e3)))
    (imagExpr e0 e1 e2 e3) rfl

/-- The actual complex determinant minor; no quotient representative is selected. -/
def minor (p q : ComplexPair r) : ComplexScalar r :=
  QuadPoly.sub r (QuadPoly.mul r p.u q.v) (QuadPoly.mul r q.u p.v)

private theorem mul_scalar (z w : ComplexScalar r) :
    r.eqv (QuadPoly.mul r z w).scalar
      (r.sub (r.mul z.scalar w.scalar) (r.mul z.linear w.linear)) :=
  let vars := Variables.cons z.scalar (.cons z.linear
    (.cons w.scalar (.cons w.linear (Variables.nil r))))
  prove r law vars (.add (.mul e0 e2) (.mul (.neg .one) (.mul e1 e3)))
    (.sub (.mul e0 e2) (.mul e1 e3)) rfl

private theorem mul_linear (z w : ComplexScalar r) :
    r.eqv (QuadPoly.mul r z w).linear
      (r.add (r.mul z.scalar w.linear) (r.mul z.linear w.scalar)) :=
  let vars := Variables.cons z.scalar (.cons z.linear
    (.cons w.scalar (.cons w.linear (Variables.nil r))))
  prove r law vars (.add (.add (.mul e0 e3) (.mul e1 e2)) (.mul .zero (.mul e1 e3)))
    (.add (.mul e0 e3) (.mul e1 e2)) rfl

/-- The coordinate minor certificate is the canonical squared norm. -/
theorem minor_norm_eq (p q : ComplexPair r) :
    r.eqv (QuadPoly.norm r (minor r p q)) (minorNormSq r p q) :=
  let hx := law.sub_congr (mul_scalar r law p.u q.v) (mul_scalar r law q.u p.v)
  let hy := law.sub_congr (mul_linear r law p.u q.v) (mul_linear r law q.u p.v)
  law.trans (norm_eq_normSq r law (minor r p q))
    (law.add_congr (law.mul_congr hx hx) (law.mul_congr hy hy))

/-- Sum of canonical norms for one of the two coordinates. -/
def sumNorm (coordinate : ComplexPair r → ComplexScalar r)
    (xs : Sequence (ComplexPair r)) : A :=
  xs.sum r.zero r.add (fun p => QuadPoly.norm r (coordinate p))

/-- The actual finite sum of conjugate(u) times v in the quadratic algebra. -/
def innerSum (xs : Sequence (ComplexPair r)) : ComplexScalar r :=
  xs.sum (QuadPoly.zero r) (QuadPoly.add r)
    (fun p => QuadPoly.mul r (QuadPoly.conj r p.u) p.v)

private theorem sumNorm_eq (coordinate : ComplexPair r → ComplexScalar r)
    (xs : Sequence (ComplexPair r)) :
    r.eqv (sumNorm r coordinate xs)
      (xs.sum r.zero r.add (fun p => normSq r (coordinate p))) :=
  Sequence.sum_congr r law _ _ xs
    (Sequence.all_of_forall _ (fun p => norm_eq_normSq r law (coordinate p)) xs)

private theorem innerSum_scalar (xs : Sequence (ComplexPair r)) :
    r.eqv (innerSum r xs).scalar (sumRe r xs) :=
  Sequence.rec (motive := fun xs => r.eqv (innerSum r xs).scalar (sumRe r xs))
    (law.refl r.zero)
    (fun p _ ih => law.add_congr (hermitianRe_eq r law (p .false)) ih) xs

private theorem innerSum_linear (xs : Sequence (ComplexPair r)) :
    r.eqv (innerSum r xs).linear (sumIm r xs) :=
  Sequence.rec (motive := fun xs => r.eqv (innerSum r xs).linear (sumIm r xs))
    (law.refl r.zero)
    (fun p _ ih => law.add_congr (hermitianIm_eq r law (p .false)) ih) xs

private theorem canonical_gap_eq (xs : Sequence (ComplexPair r)) :
    r.eqv
      (r.sub (r.mul (sumNorm r CoordinatePair.u xs) (sumNorm r CoordinatePair.v xs))
        (QuadPoly.norm r (innerSum r xs)))
      (gramDet r xs) :=
  let hx := innerSum_scalar r law xs
  let hy := innerSum_linear r law xs
  law.sub_congr
    (law.mul_congr (sumNorm_eq r law CoordinatePair.u xs) (sumNorm_eq r law CoordinatePair.v xs))
    (law.trans (norm_eq_normSq r law (innerSum r xs))
      (law.add_congr (law.mul_congr hx hx) (law.mul_congr hy hy)))

private theorem minor_sum_norm_eq (xs : Sequence (ComplexPair r)) :
    r.eqv (xs.sumPairs r.zero r.add (fun p q => QuadPoly.norm r (minor r p q)))
      (minorSquares r xs) :=
  Sequence.rec (motive := fun xs =>
    r.eqv (xs.sumPairs r.zero r.add (fun p q => QuadPoly.norm r (minor r p q)))
      (minorSquares r xs))
    (law.refl r.zero)
    (fun p tail ih => law.add_congr
      (Sequence.sum_congr r law _ _ tail
        (Sequence.all_of_forall _ (fun q => minor_norm_eq r law (p .false) q) tail)) ih) xs

/-- Lagrange--Gram for the canonical quadratic-algebra norm and Hermitian sum. -/
theorem lagrange_gram_norm (xs : Sequence (ComplexPair r)) :
    r.eqv
      (r.sub (r.mul (sumNorm r CoordinatePair.u xs) (sumNorm r CoordinatePair.v xs))
        (QuadPoly.norm r (innerSum r xs)))
      (xs.sumPairs r.zero r.add (fun p q => QuadPoly.norm r (minor r p q))) :=
  law.trans (canonical_gap_eq r law xs)
    (law.trans (lagrange_gram r law xs) (law.symm (minor_sum_norm_eq r law xs)))

omit law

/-- Exact rational Cauchy--Schwarz for canonical complex norms and products. -/
theorem rational_cauchy_schwarz_norm (xs : Sequence (ComplexPair rationalRing)) :
    (QuadPoly.norm rationalRing (innerSum rationalRing xs)).Le
      ((sumNorm rationalRing CoordinatePair.u xs).mul
        (sumNorm rationalRing CoordinatePair.v xs)) :=
  let a := QuadPoly.norm rationalRing (innerSum rationalRing xs)
  let b := (sumNorm rationalRing CoordinatePair.u xs).mul
    (sumNorm rationalRing CoordinatePair.v xs)
  have nonneg : RatioNonneg (minorSquares rationalRing xs) :=
    Sequence.sum_pairs_closed rationalRing RatioNonneg (Int.NonNeg.mk Nat.zero) ratio_nonneg_add
      (minorNormSq rationalRing)
      (fun p q => ratio_nonneg_add _ _ (ratio_nonneg_square (minorRe rationalRing p q))
        (ratio_nonneg_square (minorIm rationalRing p q))) xs
  ratio_le_of_gap a b (minorSquares rationalRing xs)
    (rationalRingLaws.trans (canonical_gap_eq rationalRing rationalRingLaws xs)
      (lagrange_gram rationalRing rationalRingLaws xs)) nonneg
end Omega.LagrangeSchur.ComplexGram
