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

/-- The difference `t - t̄` of the generator and its conjugate, which is `-b + 2t`. -/
def generatorGap (r : CommRingOps A rel) : QuadPoly A b c :=
  sub r (alpha r) (conj r (alpha r))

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

private theorem conj_fixed_of_cayley_eq {z w : QuadPoly A b c} (hz : IsUnit f.ring z)
    (hw : IsUnit f.ring w) (h : Equivalent f.ring (cayley f z) (cayley f w)) :
    let u := mul f.ring z (conj f.ring w)
    Equivalent f.ring (conj f.ring u) u :=
  let R := law.ring
  let k := cayley f w
  trans R (conj_mul R z (conj f.ring w))
    (trans R (mul_congr R (refl R (conj f.ring z)) (conj_conj R w))
      (trans R (mul_congr R (refl R (conj f.ring z)) (symm R (cayley_mul_conj law hw)))
        (trans R (prove (ring f.ring) (ringLaws (b := b) (c := c) R) (.cons k
            (.cons (conj f.ring z) (.cons (conj f.ring w) (.nil (ring f.ring)))))
            (e1.mul (e0.mul e2)) ((e0.mul e1).mul e2) rfl)
          (mul_congr R ((cayley_eq_iff law hz k).mp h) (refl R (conj f.ring w))))))

private theorem multiple_of_linear_zero {z w : QuadPoly A b c} (hz : IsUnit f.ring z)
    (hw : IsUnit f.ring w)
    (hy : f.ring.eqv (mul f.ring z (conj f.ring w)).linear f.ring.zero) :
    Exists fun s => And (Not (f.ring.eqv s f.ring.zero))
      (Equivalent f.ring z (scale f.ring s w)) :=
  let R := law.ring
  let i := f.inv (norm f.ring w)
  let s := f.ring.mul (mul f.ring z (conj f.ring w)).scalar i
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
  Exists.intro s (And.intro (scalar_ne_zero law hz hs) hs)

/-- For nonzero discriminant two invertible elements have the same Cayley value exactly when they
differ by a nonzero scalar. This needs no decision whether an element is zero. -/
theorem cayley_eq_cayley_iff_of_discriminant_ne_zero
    (hd : Not (f.ring.eqv (discriminant f.ring b c) f.ring.zero)) {z w : QuadPoly A b c}
    (hz : IsUnit f.ring z) (hw : IsUnit f.ring w) :
    Iff (Equivalent f.ring (cayley f z) (cayley f w))
      (Exists fun s => And (Not (f.ring.eqv s f.ring.zero))
        (Equivalent f.ring z (scale f.ring s w))) :=
  Iff.intro
    (fun h =>
      have fixed := conj_fixed_of_cayley_eq law hz hw h
      multiple_of_linear_zero law hz hw (law.eq_zero_of_mul hd
        (proveOf₂ law.ring (coords (mul f.ring z (conj f.ring w)) (.nil f.ring))
          ((dE e0 e1).mul e3) .zero e0 (e2.add (e0.mul e3)) e2 (Expr.two.mul e1).neg e3.neg e3
          fixed.left fixed.right rfl)))
    (fun h => h.elim fun _ hs => cayley_scale law hw hz hs.right)

/-- Two invertible elements have the same Cayley value exactly when they differ by a nonzero
scalar, or when `2 = 0` and `b = 0`. Zero must be decidable in the field, to separate the two
cases. -/
theorem cayley_eq_cayley_iff (dec : f.ring.DecidableZero) {z w : QuadPoly A b c}
    (hz : IsUnit f.ring z) (hw : IsUnit f.ring w) :
    Iff (Equivalent f.ring (cayley f z) (cayley f w))
      (Or (Exists fun s => And (Not (f.ring.eqv s f.ring.zero))
          (Equivalent f.ring z (scale f.ring s w)))
        (And (f.ring.eqv f.ring.two f.ring.zero) (f.ring.eqv b f.ring.zero))) :=
  let R := law.ring
  Iff.intro
    (fun h => (self_conj law dec (conj_fixed_of_cayley_eq law hz hw h)).elim
      (fun hy => Or.inl (multiple_of_linear_zero law hz hw hy)) Or.inr)
    (Or.rec (fun h => h.elim fun _ hs => cayley_scale law hw hz hs.right)
      (fun h =>
        let trivial (t : QuadPoly A b c) (ht : IsUnit f.ring t) :
            Equivalent f.ring (cayley f t) (one f.ring) :=
          (cayley_eq_iff law ht (one f.ring)).mpr
            (trans R ((ringLaws (b := b) (c := c) R).one_mul (conj f.ring t))
              (conj_of_char_two law h.left h.right t))
        trans R (trivial z hz) (symm R (trivial w hw))))

/-- The Cayley value of an invertible element is one exactly when the element is a nonzero scalar,
or when `2 = 0` and `b = 0`, in which case conjugation is the identity. Zero must be decidable in
the field, to separate the two cases. -/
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

/-- The kernel of the Cayley map is exactly the nonzero scalars unless `2 = 0` and `b = 0`. In the
exceptional case some invertible element that is not a scalar has Cayley value one. Zero must be
decidable in the field, to separate the kernel's two cases and to choose that element. -/
theorem cayley_ker_eq_scalars_iff (dec : f.ring.DecidableZero) :
    Iff (∀ z : QuadPoly A b c, IsUnit f.ring z →
        Iff (Equivalent f.ring (cayley f z) (one f.ring))
          (Exists fun s => And (Not (f.ring.eqv s f.ring.zero))
            (Equivalent f.ring z (ofScalar f.ring s))))
      (Not (And (f.ring.eqv f.ring.two f.ring.zero) (f.ring.eqv b f.ring.zero))) :=
  let R := law.ring
  Iff.intro
    (fun h special =>
      have contradiction (x : A)
          (hn : Not (f.ring.eqv (norm f.ring (pair (b := b) (c := c) x f.ring.one)) f.ring.zero)) :
          False :=
        have hz := (isUnit_iff_norm_ne_zero law (pair (b := b) (c := c) x f.ring.one)).mpr hn
        ((h _ hz).mp ((mem_ker_cayley_iff law dec hz).mpr (Or.inr special))).elim
          (fun _ hs => law.one_ne_zero hs.right.right)
      let vars : Variables A := .cons b (.cons c (.nil f.ring))
      (dec c).elim
        (fun hc => contradiction f.ring.one (fun hn => law.one_ne_zero
          (R.trans (R.symm (proveOf₂ R vars (nE e0 e1 .one .one) .one .one e0 .zero
            (Expr.neg .one) e1 .zero special.right hc rfl)) hn)))
        (fun hc => contradiction f.ring.zero (fun hn => hc
          (R.trans (prove f.ring R vars e1 (nE e0 e1 .zero .one).neg rfl)
            (R.trans (R.neg_congr hn) R.neg_zero)))))
    (fun h _ hz =>
      let kernel := mem_ker_cayley_iff law dec hz
      Iff.intro (fun e => (kernel.mp e).elim (fun g => g) (fun g => False.elim (h g)))
        (fun e => kernel.mpr (Or.inl e)))

private theorem isUnit_one_add
    (hd : Not (f.ring.eqv (discriminant f.ring b c) f.ring.zero)) {w : QuadPoly A b c}
    (hn : f.ring.eqv (norm f.ring w) f.ring.one)
    (hw : Not (Equivalent f.ring w (neg f.ring (one f.ring)))) :
    IsUnit f.ring (add f.ring (one f.ring) w) :=
  let R := law.ring
  let vars := coords w (.nil f.ring)
  let n₁ := nE e0 e1 (Expr.one.add e2) (Expr.zero.add e3)
  let t := tE e0 e2 e3
  let root {x : A} (h : f.ring.eqv (f.ring.square x) f.ring.zero) :
      Not (Not (f.ring.eqv x f.ring.zero)) := fun hx => law.mul_ne_zero hx hx h
  (isUnit_iff_norm_ne_zero law _).mpr (fun h0 =>
    root (law.eq_zero_of_mul hd
        (proveOf₂ R vars ((dE e0 e1).mul e3.square) .zero (t.sub .two) n₁ .zero
          (t.neg.sub .two) (nE e0 e1 e2 e3) .one h0 hn rfl)) (fun hy =>
      root (x := f.ring.add f.ring.one w.scalar)
        (proveOf₂ R vars (Expr.one.add e2).square .zero .one n₁ .zero
          ((e1.mul e3).sub (e0.mul (Expr.one.add e2))) e3 .zero h0 hy rfl) (fun hx =>
        hw (And.intro (R.eq_neg_of_add_eq_zero hx) (R.trans hy (R.symm R.neg_zero))))))

private theorem cayley_one_add {w : QuadPoly A b c}
    (hn : f.ring.eqv (norm f.ring w) f.ring.one)
    (hu : IsUnit f.ring (add f.ring (one f.ring) w)) :
    Equivalent f.ring (cayley f (add f.ring (one f.ring) w)) w :=
  let R := law.ring
  let L := ringLaws (b := b) (c := c) R
  let vars : Variables (QuadPoly A b c) :=
    .cons w (.cons (conj f.ring w) (.cons (conj f.ring (one f.ring)) (.nil (ring f.ring))))
  have conj_one : Equivalent f.ring (conj f.ring (one (b := b) (c := c) f.ring)) (one f.ring) :=
    trans R (symm R (L.one_mul _))
      ((cayley_eq_iff law (isUnit_one R) (one f.ring)).mp (cayley_one law))
  (cayley_eq_iff law hu w).mpr
    (trans R (mul_congr R (refl R w) (conj_add R (one f.ring) w))
      (proveOf₂ L vars (e0.mul (e2.add e1)) (Expr.one.add e0) e0 e2 .one .one (e0.mul e1) .one
        conj_one ((norm_eq_one_iff_mul_conj R w).mp hn) rfl))

private theorem isUnit_generatorGap
    (hd : Not (f.ring.eqv (discriminant f.ring b c) f.ring.zero)) :
    IsUnit f.ring (generatorGap (b := b) (c := c) f.ring) :=
  let R := law.ring
  let vars : Variables A := .cons b (.cons c (.nil f.ring))
  (isUnit_iff_norm_ne_zero law _).mpr (fun h => hd
    (R.trans (prove f.ring R vars (dE e0 e1)
      (nE e0 e1 (Expr.zero.sub (Expr.zero.add (e0.mul .one)))
        (Expr.one.sub (Expr.neg .one))).neg rfl)
      (R.trans (R.neg_congr h) R.neg_zero)))

private theorem cayley_generatorGap
    (hu : IsUnit f.ring (generatorGap (b := b) (c := c) f.ring)) :
    Equivalent f.ring (cayley f (generatorGap (b := b) (c := c) f.ring))
      (neg f.ring (one f.ring)) :=
  let R := law.ring
  let vars : Variables A := .cons b (.cons c (.nil f.ring))
  let u := Expr.zero.sub (Expr.zero.add (e0.mul .one))
  let v := Expr.one.sub (Expr.neg .one)
  (cayley_eq_iff law hu _).mpr
    (And.intro
      (prove f.ring R vars (sE e1 (Expr.neg .one) (Expr.neg .zero) (u.add (e0.mul v)) v.neg) u rfl)
      (prove f.ring R vars (lE e0 (Expr.neg .one) (Expr.neg .zero) (u.add (e0.mul v)) v.neg) v
        rfl))

private theorem eqv_or_not (dec : f.ring.DecidableZero) (z w : QuadPoly A b c) :
    Or (Equivalent f.ring z w) (Not (Equivalent f.ring z w)) :=
  (dec.eqv_or_not law.ring z.scalar w.scalar).elim
    (fun h => (dec.eqv_or_not law.ring z.linear w.linear).elim (fun g => Or.inl (And.intro h g))
      (fun g => Or.inr (fun e => g e.right)))
    (fun h => Or.inr (fun e => h e.left))

private theorem cayley_onto (dec : f.ring.DecidableZero)
    (hd : Not (f.ring.eqv (discriminant f.ring b c) f.ring.zero)) {w : QuadPoly A b c}
    (hn : f.ring.eqv (norm f.ring w) f.ring.one) :
    Exists fun z => And (IsUnit f.ring z) (Equivalent f.ring (cayley f z) w) :=
  (eqv_or_not law dec w (neg f.ring (one f.ring))).elim
    (fun hw =>
      have hu := isUnit_generatorGap law hd
      Exists.intro _ (And.intro hu
        (trans law.ring (cayley_generatorGap law hu) (symm law.ring hw))))
    (fun hw =>
      have hu := isUnit_one_add law hd hn hw
      Exists.intro _ (And.intro hu (cayley_one_add law hn hu)))

private theorem b_eq_zero (dec : f.ring.DecidableZero)
    (hd : f.ring.eqv (discriminant f.ring b c) f.ring.zero)
    (h2 : f.ring.eqv f.ring.two f.ring.zero) : f.ring.eqv b f.ring.zero :=
  let vars : Variables A := .cons b (.cons c (.nil f.ring))
  law.eq_zero_of_square dec (proveOf₂ law.ring vars e0.square .zero .one (dE e0 e1) .zero
    (Expr.two.mul e1).neg .two .zero hd h2 rfl)

/-- For nonzero discriminant the Cayley map identifies the invertible elements up to nonzero
scalars with the elements of norm one: it is multiplicative, equals `z / z̄`, takes values of norm
one, separates elements that are not scalar multiples of each other, and reaches every `w` of norm
one, at `1 + w` when `w ≠ -1` and at `t - t̄` when `w = -1`. Only the clause that every `w` of norm
one is reached assumes that zero is decidable in the field, to tell `w = -1` from `w ≠ -1`. -/
theorem cayley_quotient_equiv
    (hd : Not (f.ring.eqv (discriminant f.ring b c) f.ring.zero)) :
    And (∀ z : QuadPoly A b c, IsUnit f.ring z →
        And (f.ring.eqv (norm f.ring (cayley f z)) f.ring.one)
          (Equivalent f.ring (mul f.ring (cayley f z) (conj f.ring z)) z))
    (And (∀ z w : QuadPoly A b c, IsUnit f.ring z → IsUnit f.ring w →
        Equivalent f.ring (cayley f (mul f.ring z w)) (mul f.ring (cayley f z) (cayley f w)))
    (And (∀ z w : QuadPoly A b c, IsUnit f.ring z → IsUnit f.ring w →
        Iff (Equivalent f.ring (cayley f z) (cayley f w))
          (Exists fun s => And (Not (f.ring.eqv s f.ring.zero))
            (Equivalent f.ring z (scale f.ring s w))))
    (And (f.ring.DecidableZero → ∀ w : QuadPoly A b c, f.ring.eqv (norm f.ring w) f.ring.one →
        Exists fun z => And (IsUnit f.ring z) (Equivalent f.ring (cayley f z) w))
    (And (∀ w : QuadPoly A b c, f.ring.eqv (norm f.ring w) f.ring.one →
        Not (Equivalent f.ring w (neg f.ring (one f.ring))) →
        And (IsUnit f.ring (add f.ring (one f.ring) w))
          (Equivalent f.ring (cayley f (add f.ring (one f.ring) w)) w))
      (And (IsUnit f.ring (generatorGap (b := b) (c := c) f.ring))
        (Equivalent f.ring (cayley f (generatorGap (b := b) (c := c) f.ring))
          (neg f.ring (one f.ring)))))))) :=
  And.intro (fun _ hz => And.intro (norm_cayley law hz) (cayley_mul_conj law hz))
    (And.intro (fun _ _ hz hw => cayley_mul law hz hw)
      (And.intro
        (fun _ _ hz hw => cayley_eq_cayley_iff_of_discriminant_ne_zero law hd hz hw)
        (And.intro (fun dec _ hn => cayley_onto law dec hd hn)
          (And.intro
            (fun _ hn hw =>
              have hu := isUnit_one_add law hd hn hw
              And.intro hu (cayley_one_add law hn hu))
            (And.intro (isUnit_generatorGap law hd)
              (cayley_generatorGap law (isUnit_generatorGap law hd)))))))

/-- An element is a Cayley value of an invertible element exactly when it has norm one and either
`1 + w` is invertible, or `w = -1` and the discriminant is nonzero or `2 = 0`. Zero must be
decidable in the field, to split on the discriminant, on `2` and on `w = -1`. -/
theorem mem_range_cayley_iff (dec : f.ring.DecidableZero) (w : QuadPoly A b c) :
    Iff (Exists fun z => And (IsUnit f.ring z) (Equivalent f.ring (cayley f z) w))
      (And (f.ring.eqv (norm f.ring w) f.ring.one)
        (Or (IsUnit f.ring (add f.ring (one f.ring) w))
          (And (Equivalent f.ring w (neg f.ring (one f.ring)))
            (Or (Not (f.ring.eqv (discriminant f.ring b c) f.ring.zero))
              (f.ring.eqv f.ring.two f.ring.zero))))) :=
  let R := law.ring
  let L := ringLaws (b := b) (c := c) R
  Iff.intro
    (fun h => h.elim fun z hz =>
      have hn : f.ring.eqv (norm f.ring w) f.ring.one :=
        R.trans (R.symm (norm_congr R hz.right)) (norm_cayley law hz.left)
      have hzn := (isUnit_iff_norm_ne_zero law z).mp hz.left
      And.intro hn ((dec (discriminant f.ring b c)).elim
        (fun hd => (dec f.ring.two).elim
          (fun h2 =>
            have hb := b_eq_zero law dec hd h2
            have hw : Equivalent f.ring w (one f.ring) :=
              trans R (symm R hz.right)
                ((mem_ker_cayley_iff law dec hz.left).mpr (Or.inr (And.intro h2 hb)))
            have sign : f.ring.eqv f.ring.one (f.ring.neg f.ring.one) :=
              R.eq_neg_of_add_eq_zero h2
            Or.inr (And.intro
              (trans R hw (And.intro sign (R.symm R.neg_zero))) (Or.inr h2)))
          (fun h2 => Or.inl ((isUnit_iff_norm_ne_zero law _).mpr (fun h0 =>
            let u := add f.ring (one f.ring) w
            let zc := conj f.ring z
            have relation := (cayley_eq_iff law hz.left w).mp hz.right
            have sum : Equivalent f.ring (mul f.ring u zc) (ofScalar f.ring (trace f.ring z)) :=
              trans R (proveOf L (.cons w (.cons z (.cons zc (.nil (ring f.ring)))))
                ((Expr.one.add e0).mul e2) (e1.add e2) .one (e0.mul e2) e1 relation rfl)
                (add_conj R z)
            have ht : f.ring.eqv (f.ring.square (trace f.ring z)) f.ring.zero :=
              R.trans (prove f.ring R (coords z (.nil f.ring)) (tE e0 e2 e3).square
                  (nE e0 e1 (tE e0 e2 e3) .zero) rfl)
                (R.trans (R.symm (norm_congr R sum))
                  (R.trans (norm_mul R u zc)
                    (R.trans (R.mul_congr h0 (R.refl _)) (R.zero_mul _))))
            law.mul_ne_zero (law.mul_ne_zero h2 h2) hzn
              (proveOf₂ R (coords z (.nil f.ring)) (Expr.two.square.mul (nE e0 e1 e2 e3)) .zero
                .one (tE e0 e2 e3).square .zero e3.square.neg (dE e0 e1) .zero ht hd rfl)))))
        (fun hd => (eqv_or_not law dec w (neg f.ring (one f.ring))).elim
          (fun hw => Or.inr (And.intro hw (Or.inl hd)))
          (fun hw => Or.inl (isUnit_one_add law hd hn hw)))))
    (fun h => h.right.elim
      (fun hu => Exists.intro _ (And.intro hu (cayley_one_add law h.left hu)))
      (fun hw => hw.right.elim (fun hd => cayley_onto law dec hd h.left)
        (fun h2 =>
          have sign : f.ring.eqv f.ring.one (f.ring.neg f.ring.one) :=
            R.eq_neg_of_add_eq_zero h2
          have flip : Equivalent f.ring (one (b := b) (c := c) f.ring) (neg f.ring (one f.ring)) :=
            And.intro sign (R.symm R.neg_zero)
          Exists.intro (one f.ring) (And.intro (isUnit_one R)
            (trans R (cayley_one law) (trans R flip (symm R hw.left)))))))

/-- The Cayley map reaches every element of norm one exactly when the discriminant is nonzero, or
when `2 = 0` and `c` is not a square. In the second case with `b = 0` the algebra is a purely
inseparable extension, whose only element of norm one is one. Zero must be decidable in the field,
to split on the discriminant, on `2`, on `b` and on the coefficients of `w`. -/
theorem cayley_surjective_iff (dec : f.ring.DecidableZero) :
    Iff (∀ w : QuadPoly A b c, f.ring.eqv (norm f.ring w) f.ring.one →
        Exists fun z => And (IsUnit f.ring z) (Equivalent f.ring (cayley f z) w))
      (Or (Not (f.ring.eqv (discriminant f.ring b c) f.ring.zero))
        (And (f.ring.eqv f.ring.two f.ring.zero)
          (Not (Exists fun s => f.ring.eqv (f.ring.square s) c)))) :=
  let R := law.ring
  Iff.intro
    (fun onto => (dec (discriminant f.ring b c)).elim
      (fun hd => Or.inr ((dec f.ring.two).elim
        (fun h2 => And.intro h2 (fun root => root.elim fun s hs =>
          have hb := b_eq_zero law dec hd h2
          let vars : Variables A := .cons b (.cons c (.cons s (.nil f.ring)))
          let w : QuadPoly A b c := pair (f.ring.add f.ring.one s) f.ring.one
          let mid := (Expr.one.add (Expr.two.mul e2)).add (e0.mul (Expr.one.add e2))
          have hn : f.ring.eqv (norm f.ring w) f.ring.one :=
            R.trans (proveOf R vars (nE e0 e1 (Expr.one.add e2) .one) mid .one e2.square e1 hs rfl)
              (proveOf₂ R vars mid .one e2 .two .zero (Expr.one.add e2) e0 .zero h2 hb rfl)
          (onto w hn).elim fun _ hz => law.one_ne_zero
            (trans R (symm R hz.right)
              ((mem_ker_cayley_iff law dec hz.left).mpr (Or.inr (And.intro h2 hb)))).right))
        (fun h2 =>
          let m : QuadPoly A b c := neg f.ring (one f.ring)
          have hn : f.ring.eqv (norm f.ring m) f.ring.one :=
            prove f.ring R (.cons b (.cons c (.nil f.ring)))
              (nE e0 e1 (Expr.neg .one) (Expr.neg .zero)) .one rfl
          False.elim (((mem_range_cayley_iff law dec m).mp (onto m hn)).right.elim
            (fun hu => (isUnit_iff_norm_ne_zero law _).mp hu
              (prove f.ring R (.cons b (.cons c (.nil f.ring)))
                (nE e0 e1 (Expr.one.sub .one) (Expr.zero.sub .zero)) .zero rfl))
            (fun h => h.right.elim (fun g => g hd) h2)))))
      Or.inl)
    (fun h w hn => h.elim (fun hd => cayley_onto law dec hd hn) (fun special =>
      have h2 := special.left
      (dec b).elim
        (fun hb =>
          let x := w.scalar
          let y := w.linear
          let vars (i : A) := coords w (.cons i (.nil f.ring))
          let sum := (Expr.one.add e2).square
          have hy : f.ring.eqv y f.ring.zero := (dec y).elim (fun e => e) (fun hy =>
            let i := f.inv y
            have squares : f.ring.eqv (f.ring.square (f.ring.add f.ring.one x))
                (f.ring.mul c (f.ring.square y)) :=
              let mid := (e1.mul e3.square).add (Expr.two.mul (Expr.one.add e2))
              R.trans (proveOf₂ R (vars i) sum mid .one (nE e0 e1 e2 e3) .one (e2.mul e3).neg e0
                  .zero hn hb rfl)
                (proveOf R (vars i) mid (e1.mul e3.square) (Expr.one.add e2) .two .zero h2 rfl)
            False.elim (special.right (Exists.intro (f.ring.mul (f.ring.add f.ring.one x) i)
              (proveOf₂ R (vars i) ((Expr.one.add e2).mul e4).square e1 e4.square sum
                (e1.mul e3.square) (e1.mul ((e3.mul e4).add .one)) (e3.mul e4) .one squares
                (law.mul_inv hy) rfl))))
          have hx2 : f.ring.eqv (f.ring.square x) f.ring.one :=
            proveOf₂ R (vars x) e2.square .one .one (nE e0 e1 e2 e3) .one
              ((e1.mul e3).sub (e0.mul e2)) e3 .zero hn hy rfl
          have hx : f.ring.eqv x f.ring.one := R.sub_eq_zero_iff.mp (law.eq_zero_of_square dec
            (proveOf₂ R (vars x) (e2.sub .one).square .zero .one e2.square .one
              (Expr.one.sub e2) .two .zero hx2 h2 rfl))
          Exists.intro (one f.ring) (And.intro (isUnit_one R)
            (trans R (cayley_one law) (symm R (And.intro hx hy)))))
        (fun hb => cayley_onto law dec (fun hd => hb (b_eq_zero law dec hd h2)) hn)))

end Field

end Omega.QuadPoly
