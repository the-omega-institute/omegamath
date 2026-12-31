/-
Copyright (c) 2027 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Geometry.Qubit
public import OmegaMath.Geometry.MirrorEntanglement

/-!
Omega original. AXIOM-Ω §10 (velocity), algebraic identities.

Congruence acts on matrix entries over every ring. The Pauli chart has index two
over the integers: the unimodular shear with first row (1,1) sends I to a matrix
of trace 3. We expose the doubled output unconditionally and use an explicit
inverse of two only to return to the original chart. No positivity or division
is needed for the homogeneous distance or the two-qubit identities.
-/

noncomputable section
@[expose] public section

namespace Omega.Velocity
open Polynomial
open RingQuaternion (Complex ComplexMatrix)
open Qubit (Vector dot normSq cross)
open Composite (determinant PairState matrix concurrenceSqNum)

structure Herm2 (A : Type) where
  t : A
  space : Vector A

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

def pauli (h : Herm2 A) : ComplexMatrix A :=
  let v := h.space
  ⟨⟨r.add h.t v.z, r.zero⟩, ⟨v.x, r.neg v.y⟩, ⟨v.x, v.y⟩, ⟨r.sub h.t v.z, r.zero⟩⟩

def det (h : Herm2 A) : A := r.sub (r.square h.t) (normSq r h.space)
def B (h k : Herm2 A) : A := r.sub (r.mul h.t k.t) (dot r h.space k.space)
def factor (g : ComplexMatrix A) : A := Complex.normSq r (determinant r g)

def identity : ComplexMatrix A :=
  ⟨⟨r.one, r.zero⟩, ⟨r.zero, r.zero⟩, ⟨r.zero, r.zero⟩, ⟨r.one, r.zero⟩⟩

def adjugate (m : ComplexMatrix A) : ComplexMatrix A :=
  let minus := fun z : Complex A => Complex.mk (r.neg z.re) (r.neg z.im)
  ⟨m.downDown, minus m.upDown, minus m.downUp, m.upUp⟩

def congruence (g m : ComplexMatrix A) : ComplexMatrix A :=
  ComplexMatrix.mul r (ComplexMatrix.mul r g m) (ComplexMatrix.adjoint r g)

def plus (m n : ComplexMatrix A) : ComplexMatrix A :=
  let add := Complex.add r
  ⟨add m.upUp n.upUp, add m.upDown n.upDown, add m.downUp n.downUp, add m.downDown n.downDown⟩

/-- Twice the Minkowski pairing in matrix coordinates. -/
def polar (m n : ComplexMatrix A) : A :=
  r.sub (determinant r (plus r m n)).re
    (r.add (determinant r m).re (determinant r n).re)

private def four := Nat.zero.succ.succ.succ.succ
private def eight := four.succ.succ.succ.succ
private def symMat (n : Nat) : ComplexMatrix Expr :=
  let u := RingQuaternion.variables n
  let v := RingQuaternion.variables n.succ.succ.succ.succ
  ⟨⟨u.w, u.x⟩, ⟨u.y, u.z⟩, ⟨v.w, v.x⟩, ⟨v.y, v.z⟩⟩

private def X := symMat Nat.zero
private def Y := symMat eight
private def Z := symMat eight.succ.succ.succ.succ.succ.succ.succ.succ
private def coords (m : ComplexMatrix A) (v : Variables A) :=
  let pair := fun a b : Complex A => RingQuaternion.mk a.re a.im b.re b.im
  RingQuaternion.values (pair m.upUp m.upDown) (RingQuaternion.values (pair m.downUp m.downDown) v)

private def H : Herm2 Expr := ⟨e0, ⟨e1, e2, e3⟩⟩
private def K : Herm2 Expr := ⟨e4, ⟨e5, e6, e7⟩⟩
private def entries (h : Herm2 A) (v : Variables A) :=
  RingQuaternion.values ⟨h.t, h.space.x, h.space.y, h.space.z⟩ v

variable {r} (law : r.Laws)
include law

theorem trace_pauli (h : Herm2 A) :
    Complex.Equiv r (ComplexMatrix.trace r (pauli r h)) ⟨r.mul r.two h.t, r.zero⟩ :=
  ⟨prove r law (entries h (.nil r)) (ComplexMatrix.trace exprRing (pauli exprRing H)).re
    (Expr.two.mul e0) rfl, law.add_zero _⟩

theorem det_pauli (h : Herm2 A) :
    Complex.Equiv r (determinant r (pauli r h)) ⟨det r h, r.zero⟩ :=
  let d := determinant exprRing (pauli exprRing H)
  ⟨prove r law (entries h (.nil r)) d.re (det exprRing H) rfl,
    prove r law (entries h (.nil r)) d.im .zero rfl⟩

theorem self_pair (h : Herm2 A) : r.eqv (B r h h) (det r h) := law.refl _

theorem polarization (h k : Herm2 A) :
    Complex.Equiv r (ComplexMatrix.trace r
      (ComplexMatrix.mul r (pauli r h) (adjugate r (pauli r k)))) ⟨r.mul r.two (B r h k), r.zero⟩ :=
  let e := exprRing
  let t := ComplexMatrix.trace e (ComplexMatrix.mul e (pauli e H) (adjugate e (pauli e K)))
  let v := entries h (entries k (.nil r))
  ⟨prove r law v t.re (Expr.two.mul (B e H K)) rfl, prove r law v t.im .zero rfl⟩

theorem polar_pauli (h k : Herm2 A) :
    r.eqv (polar r (pauli r h) (pauli r k)) (r.mul r.two (B r h k)) :=
  let e := exprRing
  prove r law (entries h (entries k (.nil r))) (polar e (pauli e H) (pauli e K))
    (Expr.two.mul (B e H K)) rfl

private theorem cmul {a b c d : Complex A} (h : Complex.Equiv r a b) (k : Complex.Equiv r c d) :
    Complex.Equiv r (Complex.mul r a c) (Complex.mul r b d) :=
  ⟨law.sub_congr (law.mul_congr h.left k.left) (law.mul_congr h.right k.right),
    law.add_congr (law.mul_congr h.left k.right) (law.mul_congr h.right k.left)⟩

private theorem cadd {a b c d : Complex A} (h : Complex.Equiv r a b) (k : Complex.Equiv r c d) :
    Complex.Equiv r (Complex.add r a c) (Complex.add r b d) :=
  ⟨law.add_congr h.left k.left, law.add_congr h.right k.right⟩

private theorem mt {a b c : ComplexMatrix A} (h : ComplexMatrix.Equiv r a b)
    (k : ComplexMatrix.Equiv r b c) : ComplexMatrix.Equiv r a c :=
  have step : ∀ {u v w : Complex A}, Complex.Equiv r u v → Complex.Equiv r v w →
      Complex.Equiv r u w := fun p q => ⟨law.trans p.left q.left, law.trans p.right q.right⟩
  ⟨step h.left k.left, step h.right.left k.right.left, step h.right.right.left k.right.right.left,
    step h.right.right.right k.right.right.right⟩

private theorem mr (a : ComplexMatrix A) : ComplexMatrix.Equiv r a a :=
  ⟨⟨law.refl _, law.refl _⟩, ⟨law.refl _, law.refl _⟩,
    ⟨law.refl _, law.refl _⟩, ⟨law.refl _, law.refl _⟩⟩

private theorem mm {a b c d : ComplexMatrix A} (h : ComplexMatrix.Equiv r a b)
    (k : ComplexMatrix.Equiv r c d) :
    ComplexMatrix.Equiv r (ComplexMatrix.mul r a c) (ComplexMatrix.mul r b d) :=
  ⟨cadd law (cmul law h.left k.left) (cmul law h.right.left k.right.right.left),
    cadd law (cmul law h.left k.right.left) (cmul law h.right.left k.right.right.right),
    cadd law (cmul law h.right.right.left k.left) (cmul law h.right.right.right k.right.right.left),
    cadd law (cmul law h.right.right.left k.right.left) (cmul law h.right.right.right k.right.right.right)⟩

private theorem det_congr {a b : ComplexMatrix A} (h : ComplexMatrix.Equiv r a b) :
    r.eqv (determinant r a).re (determinant r b).re :=
  law.sub_congr (cmul law h.left h.right.right.right).left
    (cmul law h.right.left h.right.right.left).left

set_option maxHeartbeats 2000000 in
theorem det_mul (m n : ComplexMatrix A) :
    Complex.Equiv r (determinant r (ComplexMatrix.mul r m n))
      (Complex.mul r (determinant r m) (determinant r n)) :=
  let e := exprRing
  let a := determinant e (ComplexMatrix.mul e X Y)
  let b := Complex.mul e (determinant e X) (determinant e Y)
  let v := coords m (coords n (.nil r))
  ⟨prove r law v a.re b.re rfl, prove r law v a.im b.im rfl⟩

private theorem det_adjoint (g : ComplexMatrix A) :
    Complex.Equiv r (determinant r (ComplexMatrix.adjoint r g)) (Complex.conj r (determinant r g)) :=
  let e := exprRing
  let a := determinant e (ComplexMatrix.adjoint e X)
  let b := Complex.conj e (determinant e X)
  let v := coords g (.nil r)
  ⟨prove r law v a.re b.re rfl, prove r law v a.im b.im rfl⟩

theorem det_congruence (g m : ComplexMatrix A) :
    r.eqv (determinant r (congruence r g m)).re (r.mul (factor r g) (determinant r m).re) :=
  let e := exprRing
  let a : Complex Expr := ⟨e0, e1⟩
  let b : Complex Expr := ⟨e2, e3⟩
  let d := determinant r g
  let f := determinant r m
  law.trans (det_mul law (ComplexMatrix.mul r g m) (ComplexMatrix.adjoint r g)).left
    (law.trans (cmul law (det_mul law g m) (det_adjoint law g)).left
      (prove r law (.cons d.re (.cons d.im (.cons f.re (.cons f.im (.nil r)))))
        (Complex.mul e (Complex.mul e a b) (Complex.conj e a)).re
        ((Complex.normSq e a).mul b.re) rfl))

set_option maxHeartbeats 2000000 in
private theorem assoc (l m n : ComplexMatrix A) :
    ComplexMatrix.Equiv r (ComplexMatrix.mul r (ComplexMatrix.mul r l m) n)
      (ComplexMatrix.mul r l (ComplexMatrix.mul r m n)) :=
  let mul := ComplexMatrix.mul exprRing
  let a := mul (mul X Y) Z
  let b := mul X (mul Y Z)
  let v := coords l (coords m (coords n (.nil r)))
  ⟨⟨prove r law v a.upUp.re b.upUp.re rfl, prove r law v a.upUp.im b.upUp.im rfl⟩,
    ⟨prove r law v a.upDown.re b.upDown.re rfl, prove r law v a.upDown.im b.upDown.im rfl⟩,
    ⟨prove r law v a.downUp.re b.downUp.re rfl, prove r law v a.downUp.im b.downUp.im rfl⟩,
    ⟨prove r law v a.downDown.re b.downDown.re rfl, prove r law v a.downDown.im b.downDown.im rfl⟩⟩

private theorem adj_mul (m n : ComplexMatrix A) :
    ComplexMatrix.Equiv r (ComplexMatrix.adjoint r (ComplexMatrix.mul r m n))
      (ComplexMatrix.mul r (ComplexMatrix.adjoint r n) (ComplexMatrix.adjoint r m)) :=
  let mul := ComplexMatrix.mul exprRing
  let adj := ComplexMatrix.adjoint exprRing
  let a := adj (mul X Y)
  let b := mul (adj Y) (adj X)
  let v := coords m (coords n (.nil r))
  ⟨⟨prove r law v a.upUp.re b.upUp.re rfl, prove r law v a.upUp.im b.upUp.im rfl⟩,
    ⟨prove r law v a.upDown.re b.upDown.re rfl, prove r law v a.upDown.im b.upDown.im rfl⟩,
    ⟨prove r law v a.downUp.re b.downUp.re rfl, prove r law v a.downUp.im b.downUp.im rfl⟩,
    ⟨prove r law v a.downDown.re b.downDown.re rfl, prove r law v a.downDown.im b.downDown.im rfl⟩⟩

theorem congruence_identity (m : ComplexMatrix A) :
    ComplexMatrix.Equiv r (congruence r (identity r) m) m :=
  let a := congruence exprRing (identity exprRing) X
  let b := X
  let v := coords m (.nil r)
  ⟨⟨prove r law v a.upUp.re b.upUp.re rfl, prove r law v a.upUp.im b.upUp.im rfl⟩,
    ⟨prove r law v a.upDown.re b.upDown.re rfl, prove r law v a.upDown.im b.upDown.im rfl⟩,
    ⟨prove r law v a.downUp.re b.downUp.re rfl, prove r law v a.downUp.im b.downUp.im rfl⟩,
    ⟨prove r law v a.downDown.re b.downDown.re rfl, prove r law v a.downDown.im b.downDown.im rfl⟩⟩

private theorem ms {a b : ComplexMatrix A} (h : ComplexMatrix.Equiv r a b) :
    ComplexMatrix.Equiv r b a :=
  have step : ∀ {u v : Complex A}, Complex.Equiv r u v → Complex.Equiv r v u :=
    fun p => ⟨law.symm p.left, law.symm p.right⟩
  ⟨step h.left, step h.right.left, step h.right.right.left, step h.right.right.right⟩

theorem congruence_comp (g f m : ComplexMatrix A) :
    ComplexMatrix.Equiv r (congruence r (ComplexMatrix.mul r g f) m)
      (congruence r g (congruence r f m)) :=
  let mul := ComplexMatrix.mul r
  let adj := ComplexMatrix.adjoint r
  let n := mul f m
  mt law (mm law (assoc law g f m) (adj_mul law g f))
    (mt law (ms law (assoc law (mul g n) (adj f) (adj g)))
      (mm law (assoc law g n (adj f)) (mr law (adj g))))

private theorem madd {a b c d : ComplexMatrix A} (h : ComplexMatrix.Equiv r a b)
    (k : ComplexMatrix.Equiv r c d) : ComplexMatrix.Equiv r (plus r a c) (plus r b d) :=
  ⟨cadd law h.left k.left, cadd law h.right.left k.right.left,
    cadd law h.right.right.left k.right.right.left, cadd law h.right.right.right k.right.right.right⟩

private theorem left_dist (l m n : ComplexMatrix A) :
    ComplexMatrix.Equiv r (ComplexMatrix.mul r l (plus r m n))
      (plus r (ComplexMatrix.mul r l m) (ComplexMatrix.mul r l n)) :=
  let mul := ComplexMatrix.mul exprRing
  let a := mul X (plus exprRing Y Z)
  let b := plus exprRing (mul X Y) (mul X Z)
  let v := coords l (coords m (coords n (.nil r)))
  ⟨⟨prove r law v a.upUp.re b.upUp.re rfl, prove r law v a.upUp.im b.upUp.im rfl⟩,
    ⟨prove r law v a.upDown.re b.upDown.re rfl, prove r law v a.upDown.im b.upDown.im rfl⟩,
    ⟨prove r law v a.downUp.re b.downUp.re rfl, prove r law v a.downUp.im b.downUp.im rfl⟩,
    ⟨prove r law v a.downDown.re b.downDown.re rfl, prove r law v a.downDown.im b.downDown.im rfl⟩⟩

private theorem right_dist (l m n : ComplexMatrix A) :
    ComplexMatrix.Equiv r (ComplexMatrix.mul r (plus r l m) n)
      (plus r (ComplexMatrix.mul r l n) (ComplexMatrix.mul r m n)) :=
  let mul := ComplexMatrix.mul exprRing
  let a := mul (plus exprRing X Y) Z
  let b := plus exprRing (mul X Z) (mul Y Z)
  let v := coords l (coords m (coords n (.nil r)))
  ⟨⟨prove r law v a.upUp.re b.upUp.re rfl, prove r law v a.upUp.im b.upUp.im rfl⟩,
    ⟨prove r law v a.upDown.re b.upDown.re rfl, prove r law v a.upDown.im b.upDown.im rfl⟩,
    ⟨prove r law v a.downUp.re b.downUp.re rfl, prove r law v a.downUp.im b.downUp.im rfl⟩,
    ⟨prove r law v a.downDown.re b.downDown.re rfl, prove r law v a.downDown.im b.downDown.im rfl⟩⟩

theorem polar_congruence (g m n : ComplexMatrix A) :
    r.eqv (polar r (congruence r g m) (congruence r g n)) (r.mul (factor r g) (polar r m n)) :=
  let a := ComplexMatrix.adjoint r g
  have dist := mt law (mm law (left_dist law g m n) (mr law a))
    (right_dist law (ComplexMatrix.mul r g m) (ComplexMatrix.mul r g n) a)
  have first := law.trans (law.symm (det_congr law dist)) (det_congruence law g (plus r m n))
  have rest := law.add_congr (det_congruence law g m) (det_congruence law g n)
  law.trans (law.sub_congr first rest)
    (prove r law (.cons (factor r g) (.cons (determinant r (plus r m n)).re
      (.cons (determinant r m).re (.cons (determinant r n).re (.nil r)))))
      ((e0.mul e1).sub ((e0.mul e2).add (e0.mul e3))) (e0.mul (e1.sub (e2.add e3))) rfl)

private theorem ratio {a b c x y z s : A} (ha : r.eqv a (r.mul s x)) (hb : r.eqv b (r.mul s y))
    (hc : r.eqv c (r.mul s z)) :
    r.eqv (r.mul (r.square a) (r.mul y z)) (r.mul (r.square x) (r.mul b c)) :=
  law.trans (law.mul_congr (law.mul_congr ha ha) (law.refl _))
    (law.trans (prove r law (.cons s (.cons x (.cons y (.cons z (.nil r)))))
      ((e0.mul e1).square.mul (e2.mul e3)) (e1.square.mul ((e0.mul e2).mul (e0.mul e3))) rfl)
      (law.mul_congr (law.refl _) (law.mul_congr (law.symm hb) (law.symm hc))))

/-- The distance cross-product in matrix coordinates, including singular filters. -/
theorem polar_distance (g m n : ComplexMatrix A) :
    let d := fun u => (determinant r u).re
    let f := congruence r g
    r.eqv (r.mul (r.square (polar r (f m) (f n))) (r.mul (d m) (d n)))
      (r.mul (r.square (polar r m n)) (r.mul (d (f m)) (d (f n)))) :=
  ratio law (polar_congruence law g m n) (det_congruence law g m) (det_congruence law g n)

theorem sl_factor (g : ComplexMatrix A)
    (sl : Complex.Equiv r (determinant r g) ⟨r.one, r.zero⟩) : r.eqv (factor r g) r.one :=
  law.trans (law.add_congr (law.mul_congr sl.left sl.left) (law.mul_congr sl.right sl.right))
    (prove r law (.nil r) (Expr.one.square.add Expr.zero.square) .one rfl)

private theorem unscale {a b s : A} (h : r.eqv a (r.mul s b)) (u : r.eqv s r.one) : r.eqv a b :=
  law.trans h (law.trans (law.mul_congr u (law.refl b)) (law.one_mul b))

theorem boundary_matrix (g m : ComplexMatrix A) (u : r.eqv (factor r g) r.one) :
    Iff (r.eqv (determinant r (congruence r g m)).re r.zero) (r.eqv (determinant r m).re r.zero) :=
  have h := unscale law (det_congruence law g m) u
  Iff.intro (law.trans (law.symm h)) (law.trans h)

omit law
variable (r)

/-- Read the trace, twice the lower-left entry and the diagonal difference. -/
def doubled (m : ComplexMatrix A) : Herm2 A :=
  ⟨r.add m.upUp.re m.downDown.re,
    ⟨r.mul r.two m.downUp.re, r.mul r.two m.downUp.im, r.sub m.upUp.re m.downDown.re⟩⟩

def scale (s : A) (h : Herm2 A) : Herm2 A :=
  ⟨r.mul s h.t, ⟨r.mul s h.space.x, r.mul s h.space.y, r.mul s h.space.z⟩⟩

def Same (h k : Herm2 A) : Prop :=
  And (r.eqv h.t k.t) (And (r.eqv h.space.x k.space.x)
    (And (r.eqv h.space.y k.space.y) (r.eqv h.space.z k.space.z)))

def filter (half : A) (g : ComplexMatrix A) (h : Herm2 A) : Herm2 A :=
  scale r half (doubled r (congruence r g (pauli r h)))

variable {r}
include law

/-- All four coordinates of twice the output, without any condition on two. -/
theorem doubled_congruence (g : ComplexMatrix A) (h : Herm2 A) :
    let m := congruence r g (pauli r h)
    ComplexMatrix.Equiv r (pauli r (doubled r m)) (ComplexMatrix.scale r r.two m) :=
  let e := exprRing
  let m := congruence e X (pauli e ⟨Y.upUp.re, ⟨Y.upUp.im, Y.upDown.re, Y.upDown.im⟩⟩)
  let a := pauli e (doubled e m)
  let b := ComplexMatrix.scale e e.two m
  let v := coords g (entries h (.nil r))
  ⟨⟨prove r law v a.upUp.re b.upUp.re rfl, prove r law v a.upUp.im b.upUp.im rfl⟩,
    ⟨prove r law v a.upDown.re b.upDown.re rfl, prove r law v a.upDown.im b.upDown.im rfl⟩,
    ⟨prove r law v a.downUp.re b.downUp.re rfl, prove r law v a.downUp.im b.downUp.im rfl⟩,
    ⟨prove r law v a.downDown.re b.downDown.re rfl, prove r law v a.downDown.im b.downDown.im rfl⟩⟩

/-- A Hermitian matrix in integral coordinates, retaining both diagonals independently. -/
def hermitian (r : CommRingOps A rel) (m : ComplexMatrix A) : ComplexMatrix A :=
  ⟨⟨m.upUp.re,r.zero⟩, Complex.conj r m.downUp, m.downUp, ⟨m.downDown.re,r.zero⟩⟩

/-- Even in characteristic two the diagonal entries have zero imaginary part. -/
theorem preserves_hermitian (g : ComplexMatrix A) (h : Herm2 A) :
    let m := congruence r g (pauli r h)
    ComplexMatrix.Equiv r m (hermitian r m) :=
  let e := exprRing
  let m := congruence e X (pauli e ⟨Y.upUp.re, ⟨Y.upUp.im, Y.upDown.re, Y.upDown.im⟩⟩)
  let v := coords g (entries h (.nil r))
  ⟨⟨law.refl _, prove r law v m.upUp.im .zero rfl⟩,
    ⟨prove r law v m.upDown.re m.downUp.re rfl, prove r law v m.upDown.im m.downUp.im.neg rfl⟩,
    ⟨law.refl _, law.refl _⟩, ⟨law.refl _, prove r law v m.downDown.im .zero rfl⟩⟩

private theorem polar_congr {a b c d : ComplexMatrix A}
    (h : ComplexMatrix.Equiv r a b) (k : ComplexMatrix.Equiv r c d) :
    r.eqv (polar r a c) (polar r b d) :=
  law.sub_congr (det_congr law (madd law h k))
    (law.add_congr (det_congr law h) (det_congr law k))

/-- A polynomial four-vector for all rings. Its matrix is twice the exact action. -/
def filterNum (r : CommRingOps A rel) (g : ComplexMatrix A) (h : Herm2 A) : Herm2 A :=
  doubled r (congruence r g (pauli r h))

theorem B_filterNum (g : ComplexMatrix A) (h k : Herm2 A) :
    r.eqv (B r (filterNum r g h) (filterNum r g k))
      (r.mul (r.mul (r.square r.two) (factor r g)) (B r h k)) :=
  let e := exprRing
  let a := congruence r g (pauli r h)
  let b := congruence r g (pauli r k)
  have pair := prove r law (coords a (coords b (.nil r))) (B e (doubled e X) (doubled e Y))
    (Expr.two.mul (polar e (hermitian e X) (hermitian e Y))) rfl
  have replace := polar_congr law (preserves_hermitian law g h) (preserves_hermitian law g k)
  have step := law.trans (law.symm replace) (law.trans (polar_congruence law g _ _)
    (law.mul_congr (law.refl _) (polar_pauli law h k)))
  law.trans pair (law.trans (law.mul_congr (law.refl r.two) step)
    (prove r law (.cons (factor r g) (.cons (B r h k) (.nil r)))
      (Expr.two.mul (e0.mul (Expr.two.mul e1))) ((Expr.two.square.mul e0).mul e1) rfl))

theorem det_filterNum (g : ComplexMatrix A) (h : Herm2 A) :
    r.eqv (det r (filterNum r g h)) (r.mul (r.mul (r.square r.two) (factor r g)) (det r h)) :=
  B_filterNum law g h h

/-- The factor four cancels, so the four-vector distance identity needs no ring hypotheses. -/
theorem distance_filterNum (g : ComplexMatrix A) (h k : Herm2 A) :
    let f := filterNum r g
    r.eqv (r.mul (r.square (B r (f h) (f k))) (r.mul (det r h) (det r k)))
      (r.mul (r.square (B r h k)) (r.mul (det r (f h)) (det r (f k)))) :=
  ratio law (B_filterNum law g h k) (det_filterNum law g h) (det_filterNum law g k)

private theorem scale_pauli (s : A) (h : Herm2 A) :
    ComplexMatrix.Equiv r (pauli r (scale r s h)) (ComplexMatrix.scale r s (pauli r h)) :=
  let a := pauli exprRing (scale exprRing e4 H)
  let b := ComplexMatrix.scale exprRing e4 (pauli exprRing H)
  let v := entries h (.cons s (.nil r))
  ⟨⟨prove r law v a.upUp.re b.upUp.re rfl, prove r law v a.upUp.im b.upUp.im rfl⟩,
    ⟨prove r law v a.upDown.re b.upDown.re rfl, prove r law v a.upDown.im b.upDown.im rfl⟩,
    ⟨prove r law v a.downUp.re b.downUp.re rfl, prove r law v a.downUp.im b.downUp.im rfl⟩,
    ⟨prove r law v a.downDown.re b.downDown.re rfl, prove r law v a.downDown.im b.downDown.im rfl⟩⟩

private theorem undo {s : A} (hs : r.eqv (r.mul s r.two) r.one) {x y : A}
    (h : r.eqv x (r.mul r.two y)) : r.eqv (r.mul s x) y :=
  unscale law (law.trans (law.mul_congr (law.refl s) h) (law.symm (law.mul_assoc _ _ _))) hs

theorem filter_matrix {s : A} (hs : r.eqv (r.mul s r.two) r.one) (g : ComplexMatrix A) (h : Herm2 A) :
    ComplexMatrix.Equiv r (pauli r (filter r s g h)) (congruence r g (pauli r h)) :=
  have step : ∀ {a b : Complex A}, Complex.Equiv r a (Complex.scale r r.two b) →
      Complex.Equiv r (Complex.scale r s a) b :=
    fun p => ⟨undo law hs p.left, undo law hs p.right⟩
  have d := doubled_congruence law g h
  mt law (scale_pauli law s _) ⟨step d.left, step d.right.left, step d.right.right.left,
    step d.right.right.right⟩

private theorem cancel_two {s a b : A} (hs : r.eqv (r.mul s r.two) r.one)
    (h : r.eqv (r.mul r.two a) (r.mul r.two b)) : r.eqv a b :=
  law.trans (law.symm (undo law hs (law.refl _))) (undo law hs h)

private theorem inject {s : A} (hs : r.eqv (r.mul s r.two) r.one) {h k : Herm2 A}
    (p : ComplexMatrix.Equiv r (pauli r h) (pauli r k)) : Same r h k :=
  have diag := law.sub_congr p.left.left p.right.right.right.left
  have diff := fun a b : A => prove r law (.cons a (.cons b (.nil r)))
    ((e0.add e1).sub (e0.sub e1)) (Expr.two.mul e1) rfl
  ⟨cancel_two law hs (law.trans (law.symm (trace_pauli law h).left)
      (law.trans (law.add_congr p.left.left p.right.right.right.left) (trace_pauli law k).left)),
    p.right.right.left.left, p.right.right.left.right,
    cancel_two law hs (law.trans (law.symm (diff h.t h.space.z))
      (law.trans diag (diff k.t k.space.z)))⟩

variable {s : A} (hs : r.eqv (r.mul s r.two) r.one)
include hs

theorem filter_identity (h : Herm2 A) : Same r (filter r s (identity r) h) h :=
  inject law hs (mt law (filter_matrix law hs _ _) (congruence_identity law _))

theorem filter_comp (g f : ComplexMatrix A) (h : Herm2 A) :
    Same r (filter r s (ComplexMatrix.mul r g f) h) (filter r s g (filter r s f h)) :=
  have inner := mm law (mm law (mr law g) (filter_matrix law hs f h))
    (mr law (ComplexMatrix.adjoint r g))
  inject law hs (mt law (filter_matrix law hs _ _)
    (mt law (congruence_comp law g f _) (ms law (mt law (filter_matrix law hs _ _) inner))))

theorem det_filter (g : ComplexMatrix A) (h : Herm2 A) :
    r.eqv (det r (filter r s g h)) (r.mul (factor r g) (det r h)) :=
  law.trans (law.symm (det_pauli law _).left)
    (law.trans (det_congr law (filter_matrix law hs g h))
      (law.trans (det_congruence law g _) (law.mul_congr (law.refl _) (det_pauli law h).left)))

theorem B_filter (g : ComplexMatrix A) (h k : Herm2 A) :
    r.eqv (B r (filter r s g h) (filter r s g k)) (r.mul (factor r g) (B r h k)) :=
  have a := filter_matrix law hs g h
  have b := filter_matrix law hs g k
  have step := polar_congr law a b
  cancel_two law hs (law.trans (law.symm (polar_pauli law _ _))
    (law.trans step (law.trans (polar_congruence law g _ _)
      (law.trans (law.mul_congr (law.refl _) (polar_pauli law h k))
        (prove r law (.cons (factor r g) (.cons (B r h k) (.nil r)))
          (e0.mul (Expr.two.mul e1)) (Expr.two.mul (e0.mul e1)) rfl)))))

theorem lorentz (g : ComplexMatrix A) (u : r.eqv (factor r g) r.one) (h k : Herm2 A) :
    And (r.eqv (det r (filter r s g h)) (det r h))
      (r.eqv (B r (filter r s g h) (filter r s g k)) (B r h k)) :=
  ⟨unscale law (det_filter law hs g h) u, unscale law (B_filter law hs g h k) u⟩

theorem boundary (g : ComplexMatrix A) (u : r.eqv (factor r g) r.one) (h : Herm2 A) :
    Iff (r.eqv (det r (filter r s g h)) r.zero) (r.eqv (det r h) r.zero) :=
  have p := (lorentz law hs g u h h).left
  Iff.intro (law.trans (law.symm p)) (law.trans p)

theorem hyperbolic_distance (g : ComplexMatrix A) (h k : Herm2 A) :
    let f := filter r s g
    r.eqv (r.mul (r.square (B r (f h) (f k))) (r.mul (det r h) (det r k)))
      (r.mul (r.square (B r h k)) (r.mul (det r (f h)) (det r (f k)))) :=
  ratio law (B_filter law hs g h k) (det_filter law hs g h) (det_filter law hs g k)

omit hs law
variable (r)

/-- Twice ψψ† in the Pauli chart. The time coordinate is the full squared norm. -/
def marginal (w : PairState A) : Herm2 A :=
  let m := matrix w
  doubled r (ComplexMatrix.mul r m (ComplexMatrix.adjoint r m))

def bloch (w : PairState A) := (marginal r w).space
def predictability (w : PairState A) (p : Vector A) := dot r (bloch r w) p
def visibility (w : PairState A) (p : Vector A) := cross r (bloch r w) p

variable {r}
include law

theorem marginal_time (w : PairState A) :
    r.eqv (marginal r w).t (Composite.normSq r w) :=
  let e := exprRing
  let n := Complex.normSq e
  prove r law (coords (matrix w) (.nil r)) (doubled e (ComplexMatrix.mul e X
    (ComplexMatrix.adjoint e X))).t
    (((n X.upUp).add (n X.upDown)).add ((n X.downUp).add (n X.downDown))) rfl

private def density (r : CommRingOps A rel) (m : ComplexMatrix A) : ComplexMatrix A :=
  ComplexMatrix.mul r m (ComplexMatrix.adjoint r m)


theorem marginal_matrix (w : PairState A) :
    let m := matrix w
    ComplexMatrix.Equiv r (pauli r (marginal r w))
      (ComplexMatrix.scale r r.two (ComplexMatrix.mul r m (ComplexMatrix.adjoint r m))) :=
  let e := exprRing
  let a := pauli e (doubled e (density e X))
  let b := ComplexMatrix.scale e e.two (density e X)
  let v := coords (matrix w) (.nil r)
  ⟨⟨prove r law v a.upUp.re b.upUp.re rfl, prove r law v a.upUp.im b.upUp.im rfl⟩,
    ⟨prove r law v a.upDown.re b.upDown.re rfl, prove r law v a.upDown.im b.upDown.im rfl⟩,
    ⟨prove r law v a.downUp.re b.downUp.re rfl, prove r law v a.downUp.im b.downUp.im rfl⟩,
    ⟨prove r law v a.downDown.re b.downDown.re rfl, prove r law v a.downDown.im b.downDown.im rfl⟩⟩

theorem marginal_det (w : PairState A) :
    r.eqv (det r (marginal r w)) (concurrenceSqNum r w) :=
  let e := exprRing
  let m := matrix w
  let d := determinant r m
  have scaled := prove r law (coords (density r m) (.nil r))
    (determinant e (ComplexMatrix.scale e e.two X)).re
    (Expr.two.square.mul (determinant e X).re) rfl
  have prod := law.trans (det_mul law m (ComplexMatrix.adjoint r m)).left
    (cmul law (a := d) (b := d) ⟨law.refl _, law.refl _⟩ (det_adjoint law m)).left
  let z : Complex Expr := ⟨e0, e1⟩
  have norm := law.trans prod (prove r law (.cons d.re (.cons d.im (.nil r)))
    (Complex.mul e z (Complex.conj e z)).re (Complex.normSq e z) rfl)
  law.trans (law.symm (det_pauli law _).left) (law.trans (det_congr law (marginal_matrix law w))
    (law.trans scaled (law.mul_congr (law.refl _) norm)))

theorem concurrence (w : PairState A) :
    r.eqv (r.add (normSq r (bloch r w)) (concurrenceSqNum r w)) (r.square (Composite.normSq r w)) :=
  have t := marginal_time law w
  law.trans (law.add_congr (law.refl _) (law.symm (marginal_det law w)))
    (law.trans (prove r law (.cons (normSq r (bloch r w)) (.cons (marginal r w).t (.nil r)))
      (e0.add (e1.square.sub e0)) e1.square rfl) (law.mul_congr t t))

theorem concurrence_unit (w : PairState A) (u : r.eqv (Composite.normSq r w) r.one) :
    r.eqv (r.add (normSq r (bloch r w)) (concurrenceSqNum r w)) r.one :=
  law.trans (concurrence law w) (law.trans (law.mul_congr u u) (law.mul_one _))

theorem predictability_visibility (w : PairState A) (p : Vector A) :
    r.eqv (r.mul (normSq r p) (normSq r (bloch r w)))
      (r.add (r.square (predictability r w p)) (normSq r (visibility r w p))) :=
  let e := exprRing
  let u : Vector Expr := ⟨e0, e1, e2⟩
  let v : Vector Expr := ⟨e3, e4, e5⟩
  let a := bloch r w
  prove r law (.cons a.x (.cons a.y (.cons a.z (.cons p.x (.cons p.y (.cons p.z (.nil r)))))))
    ((normSq e v).mul (normSq e u)) ((dot e u v).square.add (normSq e (cross e u v))) rfl

theorem jakob_bergou (w : PairState A) (p : Vector A) :
    r.eqv (r.add (r.add (r.square (predictability r w p)) (normSq r (visibility r w p)))
      (r.mul (normSq r p) (concurrenceSqNum r w))) (r.mul (normSq r p) (r.square (Composite.normSq r w))) :=
  law.trans (law.add_congr (law.symm (predictability_visibility law w p)) (law.refl _))
    (law.trans (law.symm (law.mul_add _ _ _)) (law.mul_congr (law.refl _) (concurrence law w)))

theorem jakob_bergou_unit (w : PairState A) (p : Vector A)
    (u : r.eqv (Composite.normSq r w) r.one) (v : r.eqv (normSq r p) r.one) :
    r.eqv (r.add (r.add (r.square (predictability r w p)) (normSq r (visibility r w p)))
      (concurrenceSqNum r w)) r.one :=
  have axis := fun a : A => law.trans (law.mul_congr v (law.refl a)) (law.one_mul a)
  law.trans (law.add_congr (law.trans (law.symm (predictability_visibility law w p)) (axis _))
    (law.refl _)) (concurrence_unit law w u)

theorem product_witness :
    And (r.eqv (normSq r (bloch r (Composite.axis r))) r.one)
      (r.eqv (concurrenceSqNum r (Composite.axis r)) r.zero) :=
  let e := exprRing
  ⟨prove r law (.nil r) (normSq e (bloch e (Composite.axis e))) .one rfl,
    prove r law (.nil r) (concurrenceSqNum e (Composite.axis e)) .zero rfl⟩

theorem mirror_witness (p : Vector A) :
    let w := Composite.mirror r
    let v := visibility r w p
    And (Same r (marginal r w) ⟨r.square r.two, ⟨r.zero, r.zero, r.zero⟩⟩)
      (And (r.eqv (concurrenceSqNum r w) (r.square (r.square r.two)))
        (And (r.eqv (predictability r w p) r.zero)
          (And (r.eqv v.x r.zero) (And (r.eqv v.y r.zero) (r.eqv v.z r.zero))))) :=
  let e := exprRing
  let a := bloch e (Composite.mirror e)
  have x := prove r law (.nil r) a.x .zero rfl
  have y := prove r law (.nil r) a.y .zero rfl
  have z := prove r law (.nil r) a.z .zero rfl
  have zero : ∀ {u : A}, r.eqv u r.zero → ∀ b, r.eqv (r.mul u b) r.zero :=
    fun h b => law.trans (law.mul_congr h (law.refl b)) (law.zero_mul b)
  have sub : ∀ {u v : A}, r.eqv u r.zero → r.eqv v r.zero → r.eqv (r.sub u v) r.zero :=
    fun h k => law.trans (law.sub_congr h k) (law.add_neg _)
  ⟨⟨law.trans (marginal_time law _) (Composite.mirror_norm law), x, y, z⟩,
    (Composite.maximal_concurrence law).left,
    law.trans (law.add_congr (zero x p.x) (law.add_congr (zero y p.y) (zero z p.z)))
      (law.trans (law.zero_add _) (law.add_zero _)),
    sub (zero y p.z) (zero z p.y), sub (zero z p.x) (zero x p.z), sub (zero x p.y) (zero y p.x)⟩

end Omega.Velocity
