/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Field.Basic
public import OmegaMath.Algebra.QuadraticExt.Discriminant
public import OmegaMath.Algebra.QuadraticExt.Polynomial.Combination
public import OmegaMath.Algebra.QuadraticExt.Units

/-!
Omega original.

The Cayley map `z ↦ z / z̄` of the quadratic algebra `K[t]/(t² = bt + c)` over a field `K`. It is
multiplicative, its values have norm one, and its fibres and its range are determined for every
`b` and `c`, also for the split algebra, for discriminant zero and in characteristic two.
Conjugation sends `x + yt` to `x + by - yt`, and the norm is `x² + bxy - cy²`.
-/

noncomputable section

@[expose] public section

namespace Omega.QuadPoly

open Polynomial

variable {A : Type} {rel : A → A → Prop} {b c : A}

/-- The Cayley map `z² / N(z)`, which is `z / z̄` at every invertible `z`. -/
def cayley (f : FieldOps A rel) (z : QuadPoly A b c) : QuadPoly A b c :=
  scale f.ring (f.inv (norm f.ring z)) (square f.ring z)

private def nE (b c x y : Expr) : Expr :=
  (x.square.add (b.mul (x.mul y))).sub (c.mul y.square)
private def sE (c x y u v : Expr) : Expr := (x.mul u).add (c.mul (y.mul v))
private def lE (b x y u v : Expr) : Expr := ((x.mul v).add (y.mul u)).add (b.mul (y.mul v))
private def dE (b c : Expr) : Expr := b.square.add (Expr.two.square.mul c)
private def tE (b x y : Expr) : Expr := (x.add x).add (b.mul y)

private def coords (z : QuadPoly A b c) (rest : Variables A) :
    Variables A :=
  .cons b (.cons c (.cons z.scalar (.cons z.linear rest)))

section Ring

variable {r : CommRingOps A rel} (law : r.Laws)
include law

/-- Conjugation respects the coefficient relation. -/
theorem conj_congr {z w : QuadPoly A b c} (h : Equivalent r z w) :
    Equivalent r (conj r z) (conj r w) :=
  And.intro (law.add_congr h.left (law.mul_congr (law.refl b) h.right)) (law.neg_congr h.right)

/-- An element and its conjugate have the same norm. -/
theorem norm_conj (z : QuadPoly A b c) : r.eqv (norm r (conj r z)) (norm r z) :=
  prove r law (coords z (.nil r)) (nE e0 e1 (e2.add (e0.mul e3)) e3.neg) (nE e0 e1 e2 e3) rfl

/-- A norm is one exactly when the element times its conjugate is one. -/
theorem norm_eq_one_iff_mul_conj (z : QuadPoly A b c) :
    Iff (r.eqv (norm r z) r.one) (Equivalent r (mul r z (conj r z)) (one r)) :=
  Iff.intro (fun h => trans law (mul_conj law z) (And.intro h (law.refl r.zero)))
    (fun h => law.trans (law.symm (mul_conj law z).left) h.left)

private theorem mul_right_cancel {z w u : QuadPoly A b c} (hu : IsUnit r u)
    (h : Equivalent r (mul r z u) (mul r w u)) : Equivalent r z w :=
  hu.elim fun v hv =>
    have undo (t : QuadPoly A b c) : Equivalent r (mul r (mul r t u) v) t :=
      trans law (mul_assoc law t u v)
        (trans law (mul_congr law (refl law t) hv) (mul_one law t))
    trans law (symm law (undo z)) (trans law (mul_congr law h (refl law v)) (undo w))

private theorem isUnit_conj {z : QuadPoly A b c} (h : IsUnit r z) : IsUnit r (conj r z) :=
  (isUnit_iff_norm_isUnit law (conj r z)).mpr
    (((isUnit_iff_norm_isUnit law z).mp h).elim fun s hs =>
      Exists.intro s (law.trans (law.mul_congr (norm_conj law z) (law.refl s)) hs))

private theorem trace_square (z : QuadPoly A b c) :
    r.eqv (r.mul (discriminant r b c) (r.square z.linear))
      (r.sub (r.square (trace r z)) (r.mul (r.square r.two) (norm r z))) :=
  prove r law (coords z (.nil r)) ((dE e0 e1).mul e3.square)
    ((tE e0 e2 e3).square.sub (Expr.two.square.mul (nE e0 e1 e2 e3))) rfl

end Ring

section Field

variable {f : FieldOps A rel} (law : f.Laws)
include law

/-- An element of a quadratic algebra over a field is invertible exactly when its norm is
nonzero. -/
theorem isUnit_iff_norm_ne_zero (z : QuadPoly A b c) :
    Iff (IsUnit f.ring z) (Not (f.ring.eqv (norm f.ring z) f.ring.zero)) :=
  let unit := isUnit_iff_norm_isUnit law.ring z
  Iff.intro (fun h => (unit.mp h).elim fun _ hs => law.ne_zero_of_mul_eq_one hs)
    (fun h => unit.mpr (Exists.intro (f.inv (norm f.ring z)) (law.mul_inv h)))

/-- At an invertible element the Cayley map is the quotient by the conjugate. -/
theorem cayley_mul_conj {z : QuadPoly A b c} (hz : IsUnit f.ring z) :
    Equivalent f.ring (mul f.ring (cayley f z) (conj f.ring z)) z :=
  let s := f.inv (norm f.ring z)
  let vars := coords z (.cons s (.nil f.ring))
  let cx := e2.add (e0.mul e3)
  let u := e4.mul (sE e1 e2 e3 e2 e3)
  let v := e4.mul (lE e0 e2 e3 e2 e3)
  have hs := law.mul_inv ((isUnit_iff_norm_ne_zero law z).mp hz)
  And.intro
    (proveOf law.ring vars (sE e1 u v cx e3.neg) e2 e2 ((nE e0 e1 e2 e3).mul e4) .one hs rfl)
    (proveOf law.ring vars (lE e0 u v cx e3.neg) e3 e3 ((nE e0 e1 e2 e3).mul e4) .one hs rfl)

/-- The value of the Cayley map at an invertible `z` is the only `w` with `w z̄ = z`. -/
theorem cayley_eq_iff {z : QuadPoly A b c} (hz : IsUnit f.ring z) (w : QuadPoly A b c) :
    Iff (Equivalent f.ring (cayley f z) w)
      (Equivalent f.ring (mul f.ring w (conj f.ring z)) z) :=
  let R := law.ring
  Iff.intro
    (fun h => trans R (mul_congr R (symm R h) (refl R (conj f.ring z))) (cayley_mul_conj law hz))
    (fun h => mul_right_cancel R (isUnit_conj R hz)
      (trans R (cayley_mul_conj law hz) (symm R h)))

/-- The Cayley value of one is one. -/
theorem cayley_one : Equivalent f.ring (cayley f (one (b := b) (c := c) f.ring)) (one f.ring) :=
  let R := law.ring
  let vars : Variables A := .cons b (.cons c (.nil f.ring))
  (cayley_eq_iff law (isUnit_one R) (one f.ring)).mpr
    (trans R ((ringLaws (b := b) (c := c) R).one_mul _)
      (And.intro (prove f.ring R vars (Expr.one.add (e0.mul .zero)) .one rfl) R.neg_zero))

/-- The Cayley map respects the coefficient relation. -/
theorem cayley_congr {z w : QuadPoly A b c} (h : Equivalent f.ring z w) :
    Equivalent f.ring (cayley f z) (cayley f w) :=
  let R := law.ring
  have hs := law.inv_congr (norm_congr R h)
  have hm := mul_congr R h h
  And.intro (R.mul_congr hs hm.left) (R.mul_congr hs hm.right)

/-- Values of the Cayley map have norm one. -/
theorem norm_cayley {z : QuadPoly A b c} (hz : IsUnit f.ring z) :
    f.ring.eqv (norm f.ring (cayley f z)) f.ring.one :=
  let R := law.ring
  let n := norm f.ring z
  let k := norm f.ring (cayley f z)
  have product : f.ring.eqv (f.ring.mul k n) n :=
    R.trans (R.mul_congr (R.refl k) (R.symm (norm_conj R z)))
      (R.trans (R.symm (norm_mul R (cayley f z) (conj f.ring z)))
        (norm_congr R (cayley_mul_conj law hz)))
  law.mul_left_cancel ((isUnit_iff_norm_ne_zero law z).mp hz)
    (R.trans (R.mul_comm n k) (R.trans product (R.symm (R.mul_one n))))

/-- The Cayley map is multiplicative on invertible elements. -/
theorem cayley_mul {z w : QuadPoly A b c} (hz : IsUnit f.ring z) (hw : IsUnit f.ring w) :
    Equivalent f.ring (cayley f (mul f.ring z w)) (mul f.ring (cayley f z) (cayley f w)) :=
  let R := law.ring
  let L := ringLaws (b := b) (c := c) R
  (cayley_eq_iff law (hz.mul R hw) _).mpr
    (trans R (mul_congr R (refl R _) (conj_mul R z w))
      (trans R (prove (ring f.ring) L (.cons (cayley f z) (.cons (cayley f w)
          (.cons (conj f.ring z) (.cons (conj f.ring w) (.nil (ring f.ring))))))
          ((e0.mul e1).mul (e2.mul e3)) ((e0.mul e2).mul (e1.mul e3)) rfl)
        (mul_congr R (cayley_mul_conj law hz) (cayley_mul_conj law hw))))

private theorem scalar_ne_zero {z w : QuadPoly A b c} (hz : IsUnit f.ring z) {s : A}
    (h : Equivalent f.ring z (scale f.ring s w)) : Not (f.ring.eqv s f.ring.zero) := fun hs =>
  let R := law.ring
  have kill (t : A) : f.ring.eqv (f.ring.mul s t) f.ring.zero :=
    R.trans (R.mul_congr hs (R.refl t)) (R.zero_mul t)
  have hz0 : Equivalent f.ring z (zero f.ring) :=
    trans R h (And.intro (kill w.scalar) (kill w.linear))
  (isUnit_iff_norm_ne_zero law z).mp hz (R.trans (norm_congr R hz0)
    (prove f.ring R (.cons b (.cons c (.nil f.ring))) (nE e0 e1 .zero .zero) .zero rfl))

private theorem cayley_scale {w : QuadPoly A b c} (hw : IsUnit f.ring w) {z : QuadPoly A b c}
    (hz : IsUnit f.ring z) {s : A} (h : Equivalent f.ring z (scale f.ring s w)) :
    Equivalent f.ring (cayley f z) (cayley f w) :=
  let R := law.ring
  have conjugate : Equivalent f.ring (conj f.ring (scale f.ring s w))
      (scale f.ring s (conj f.ring w)) :=
    let vars := coords w (.cons s (.nil f.ring))
    And.intro (prove f.ring R vars ((e4.mul e2).add (e0.mul (e4.mul e3)))
        (e4.mul (e2.add (e0.mul e3))) rfl)
      (prove f.ring R vars (e4.mul e3).neg (e4.mul e3.neg) rfl)
  (cayley_eq_iff law hz (cayley f w)).mpr
    (trans R (mul_congr R (refl R (cayley f w)) (trans R (conj_congr R h) conjugate))
      (trans R (mul_scale R s (cayley f w) (conj f.ring w))
        (trans R (scale_congr R s (cayley_mul_conj law hw)) (symm R h))))

private theorem self_conj (dec : f.ring.DecidableZero) {u : QuadPoly A b c}
    (h : Equivalent f.ring (conj f.ring u) u) :
    Or (f.ring.eqv u.linear f.ring.zero)
      (And (f.ring.eqv f.ring.two f.ring.zero) (f.ring.eqv b f.ring.zero)) :=
  let R := law.ring
  let vars := coords u (.nil f.ring)
  (dec u.linear).elim Or.inl (fun hy => Or.inr (And.intro
    (law.eq_zero_of_mul hy
      (proveOf R vars (e3.mul Expr.two) .zero (Expr.neg .one) e3.neg e3 h.right rfl))
    (law.eq_zero_of_mul hy
      (proveOf R vars (e3.mul e0) .zero .one (e2.add (e0.mul e3)) e2 h.left rfl))))

private theorem conj_of_char_two (h2 : f.ring.eqv f.ring.two f.ring.zero)
    (hb : f.ring.eqv b f.ring.zero) (u : QuadPoly A b c) :
    Equivalent f.ring (conj f.ring u) u :=
  let R := law.ring
  let vars := coords u (.nil f.ring)
  And.intro (proveOf R vars (e2.add (e0.mul e3)) e2 e3 e0 .zero hb rfl)
    (proveOf R vars e3.neg e3 e3.neg Expr.two .zero h2 rfl)

/-- Two invertible elements have the same Cayley value exactly when they differ by a nonzero
scalar, or when `2 = 0` and `b = 0`. -/
theorem cayley_eq_cayley_iff (dec : f.ring.DecidableZero) {z w : QuadPoly A b c}
    (hz : IsUnit f.ring z) (hw : IsUnit f.ring w) :
    Iff (Equivalent f.ring (cayley f z) (cayley f w))
      (Or (Exists fun s => And (Not (f.ring.eqv s f.ring.zero))
          (Equivalent f.ring z (scale f.ring s w)))
        (And (f.ring.eqv f.ring.two f.ring.zero) (f.ring.eqv b f.ring.zero))) :=
  let R := law.ring
  let L := ringLaws (b := b) (c := c) R
  Iff.intro
    (fun h =>
      let u := mul f.ring z (conj f.ring w)
      let k := cayley f w
      have hzk := (cayley_eq_iff law hz k).mp h
      have fixed : Equivalent f.ring (conj f.ring u) u :=
        trans R (conj_mul R z (conj f.ring w))
          (trans R (mul_congr R (refl R (conj f.ring z)) (conj_conj R w))
            (trans R (mul_congr R (refl R (conj f.ring z)) (symm R (cayley_mul_conj law hw)))
              (trans R (prove (ring f.ring) L (.cons k (.cons (conj f.ring z)
                  (.cons (conj f.ring w) (.nil (ring f.ring)))))
                  (e1.mul (e0.mul e2)) ((e0.mul e1).mul e2) rfl)
                (mul_congr R hzk (refl R (conj f.ring w))))))
      (self_conj law dec fixed).elim
        (fun hy =>
          let n := norm f.ring w
          let i := f.inv n
          let s := f.ring.mul u.scalar i
          have unit := law.mul_inv ((isUnit_iff_norm_ne_zero law w).mp hw)
          let vars := coords w (.cons z.scalar (.cons z.linear (.cons i (.nil f.ring))))
          let us := sE e1 e4 e5 (e2.add (e0.mul e3)) e3.neg
          let ul := lE e0 e4 e5 (e2.add (e0.mul e3)) e3.neg
          have hs : Equivalent f.ring z (scale f.ring s w) :=
            And.intro
              (proveOf₂ R vars e4 ((us.mul e6).mul e2) e4.neg ((nE e0 e1 e2 e3).mul e6) .one
                (e1.mul (e3.mul e6)) ul .zero unit hy rfl)
              (proveOf₂ R vars e5 ((us.mul e6).mul e3) e5.neg ((nE e0 e1 e2 e3).mul e6) .one
                ((e2.add (e0.mul e3)).mul e6) ul .zero unit hy rfl)
          Or.inl (Exists.intro s (And.intro (scalar_ne_zero law hz hs) hs)))
        Or.inr)
    (Or.rec (fun h => h.elim fun _ hs => cayley_scale law hw hz hs.right)
      (fun h =>
        let trivial (t : QuadPoly A b c) (ht : IsUnit f.ring t) :
            Equivalent f.ring (cayley f t) (one f.ring) :=
          (cayley_eq_iff law ht (one f.ring)).mpr
            (trans R (L.one_mul (conj f.ring t)) (conj_of_char_two law h.left h.right t))
        trans R (trivial z hz) (symm R (trivial w hw))))

/-- The Cayley value of an invertible element is one exactly when the element is a nonzero scalar,
or when `2 = 0` and `b = 0`, in which case conjugation is the identity. -/
theorem mem_ker_cayley_iff (dec : f.ring.DecidableZero) {z : QuadPoly A b c}
    (hz : IsUnit f.ring z) :
    Iff (Equivalent f.ring (cayley f z) (one f.ring))
      (Or (Exists fun s => And (Not (f.ring.eqv s f.ring.zero))
          (Equivalent f.ring z (ofScalar f.ring s)))
        (And (f.ring.eqv f.ring.two f.ring.zero) (f.ring.eqv b f.ring.zero))) :=
  let R := law.ring
  have hu := isUnit_one (b := b) (c := c) R
  have value : Equivalent f.ring (cayley f (one (b := b) (c := c) f.ring)) (one f.ring) :=
    cayley_one law
  have scalar (s : A) :
      Equivalent f.ring (scale f.ring s (one (b := b) (c := c) f.ring)) (ofScalar f.ring s) :=
    And.intro (R.mul_one s) (R.mul_zero s)
  let fibres := cayley_eq_cayley_iff law dec hz hu
  Iff.intro
    (fun h => (fibres.mp (trans R h (symm R value))).elim
      (fun e => Or.inl (e.elim fun s hs =>
        Exists.intro s (And.intro hs.left (trans R hs.right (scalar s))))) Or.inr)
    (fun h => trans R (fibres.mpr (h.elim
      (fun e => Or.inl (e.elim fun s hs =>
        Exists.intro s (And.intro hs.left (trans R hs.right (symm R (scalar s)))))) Or.inr)) value)

end Field

end Omega.QuadPoly
