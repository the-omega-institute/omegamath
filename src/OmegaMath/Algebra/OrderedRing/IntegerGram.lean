/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.OrderedRing.Certificate

/-!
Omega original.

Integer tests of the three-point form `(p + q)² + h² + 2 h (p a + q b)` with bounded weights. Three
affine inequalities on the readings `a` and `b` decide whether every bounded test is nonnegative.
-/

noncomputable section

@[expose] public section

namespace Omega.OrderedRingOps

open Omega.Polynomial

variable {A : Type} {relation : A → A → Prop} {o : OrderedRingOps A relation}

/-- The three-point form `(p + q)² + h² + 2 h (p a + q b)` with readings `a` and `b` at the
weights `p`, `q` and `h`. -/
def gramValue (r : CommRingOps A relation) (a b p q h : A) : A :=
  r.add (r.add (r.square (r.add p q)) (r.square h))
    (r.mul (r.mul r.two h) (r.add (r.mul p a) (r.mul q b)))

/-- The value of the three-point form at integer weights is nonnegative. -/
private def GramTest (o : OrderedRingOps A relation) (a b : A) (p q h : Int) : Prop :=
  o.le o.ring.zero
    (gramValue o.ring a b (o.ring.intCast p) (o.ring.intCast q) (o.ring.intCast h))

/-- The three affine inequalities for readings `y ≤ x` and integer coefficients `t`, `u`, `v`. -/
private def GramFacets (o : OrderedRingOps A relation) (x y : A) (t u v : Int) : Prop :=
  let d := o.ring.sub x y
  And (o.le (o.ring.mul (o.ring.mul o.ring.two (o.ring.intCast t)) d) o.ring.one)
    (And (o.le (o.ring.mul (o.ring.intCast u) d) (o.ring.sub o.ring.one y))
      (o.le (o.ring.mul (o.ring.intCast v) d) (o.ring.add o.ring.one x)))

private theorem gramValue_congr (R : o.ring.Laws) {a b p q h p' q' h' : A}
    (hp : o.ring.eqv p p') (hq : o.ring.eqv q q') (hh : o.ring.eqv h h') :
    o.ring.eqv (gramValue o.ring a b p q h) (gramValue o.ring a b p' q' h') :=
  R.add_congr (R.add_congr (R.mul_congr (R.add_congr hp hq) (R.add_congr hp hq))
      (R.mul_congr hh hh))
    (R.mul_congr (R.mul_congr (R.refl _) hh)
      (R.add_congr (R.mul_congr hp (R.refl a)) (R.mul_congr hq (R.refl b))))

private theorem gram_core (law : o.Laws) {x y p q h t u v : A} (hd : o.le y x)
    (h1 : o.le (o.ring.mul (o.ring.mul o.ring.two t) (o.ring.sub x y)) o.ring.one)
    (h2 : o.le (o.ring.mul u (o.ring.sub x y)) (o.ring.sub o.ring.one y))
    (h3 : o.le (o.ring.mul v (o.ring.sub x y)) (o.ring.add o.ring.one x))
    (h0 : o.le o.ring.zero h)
    (hh : o.le o.ring.zero (o.ring.mul h (o.ring.sub h o.ring.one)))
    (cases : Or (And (o.ring.eqv (o.ring.add p q) o.ring.zero) (o.le o.ring.zero (o.ring.add p t)))
      (Or (And (o.le o.ring.zero (o.ring.neg (o.ring.add p q)))
          (o.le o.ring.zero (o.ring.add p (o.ring.mul (o.ring.neg (o.ring.add p q)) u))))
        (And (o.le o.ring.zero (o.ring.add p q))
          (o.le o.ring.zero (o.ring.sub (o.ring.mul (o.ring.add p q) v) q))))) :
    o.le o.ring.zero (gramValue o.ring x y p q h) :=
  let vars := Variables.cons x (.cons y (.cons p (.cons q (.cons h (.cons t (.cons u (.cons v
    (.nil o.ring))))))))
  let d := e0.sub e1
  let n := (e2.add e3).neg
  have gap : o.NonnegAt vars d := law.sub_nonneg_iff.mpr hd
  have f1 : o.NonnegAt vars (Expr.one.sub ((Expr.two.mul e5).mul d)) := law.sub_nonneg_iff.mpr h1
  have f2 : o.NonnegAt vars ((Expr.one.sub e1).sub (e6.mul d)) := law.sub_nonneg_iff.mpr h2
  have f3 : o.NonnegAt vars ((Expr.one.add e0).sub (e7.mul d)) := law.sub_nonneg_iff.mpr h3
  have height : o.NonnegAt vars e4 := h0
  have step : o.NonnegAt vars (e4.mul (e4.sub Expr.one)) := hh
  have twice : o.NonnegAt vars (Expr.two.mul e4) :=
    law.nonnegAt_mul (law.nonnegAt_of_pos law.posAt_two) height
  show o.NonnegAt vars (gramValue exprRing e0 e1 e2 e3 e4) from
  cases.elim
    (fun c =>
      have z : o.ZeroAt vars (e2.add e3) := c.left
      have low : o.NonnegAt vars (e2.add e5) := c.right
      law.nonnegAt_of (law.nonnegAt_add
        (law.nonnegAt_add step (law.nonnegAt_mul height f1))
        (law.nonnegAt_add (law.nonnegAt_mul twice (law.nonnegAt_mul low gap))
          (law.nonnegAt_of_zero (law.zeroAt_mul z
            ((e2.add e3).add ((Expr.two.mul e4).mul e1)))))) Omega.rfl)
    (fun c => c.elim
      (fun c =>
        have pos : o.NonnegAt vars n := c.left
        have low : o.NonnegAt vars (e2.add (n.mul e6)) := c.right
        law.nonnegAt_of (law.nonnegAt_add (law.nonnegAt_square (n.sub e4))
          (law.nonnegAt_mul twice (law.nonnegAt_add (law.nonnegAt_mul pos f2)
            (law.nonnegAt_mul low gap)))) Omega.rfl)
      (fun c =>
        have pos : o.NonnegAt vars (e2.add e3) := c.left
        have low : o.NonnegAt vars (((e2.add e3).mul e7).sub e3) := c.right
        law.nonnegAt_of (law.nonnegAt_add (law.nonnegAt_square ((e2.add e3).sub e4))
          (law.nonnegAt_mul twice (law.nonnegAt_add (law.nonnegAt_mul pos f3)
            (law.nonnegAt_mul low gap)))) Omega.rfl))

/-! ### Integer weights -/

private abbrev zz : OrderedRingOps Int Eq := intOrdered
private abbrev Z : zz.Laws := intOrderedLaws

private theorem min_cases (P Q : Int) : Or (Eq (zz.min P Q) P) (Eq (zz.min P Q) Q) :=
  (Z.min_cases P Q).elim (fun h => Or.inl h.left) (fun h => Or.inr h.left)

/-- For weights within their caps and a negative sum, the cap of the smaller weight scales with the
sum. -/
private theorem scaled_cap {P Q p q : Int} (hP : Int.zero.le P) (hQ : Int.zero.le Q)
    (hp : P.neg.le p) (hq : q.le Q) (hn : Int.one.le (p.add q).neg) :
    Int.zero.le (p.add ((p.add q).neg.mul (zz.min P (Q.add Int.one)))) :=
  let vars := Variables.cons p (.cons q (.cons P (.cons Q (.nil intRing))))
  let n := (e0.add e1).neg
  have low : zz.NonnegAt vars (e0.sub e2.neg) := Z.sub_nonneg_iff.mpr hp
  have high : zz.NonnegAt vars (e3.sub e1) := Z.sub_nonneg_iff.mpr hq
  have more : zz.NonnegAt vars (n.sub Expr.one) := Z.sub_nonneg_iff.mpr hn
  have capP : zz.NonnegAt vars e2 := hP
  have capQ : zz.NonnegAt vars e3 := hQ
  (min_cases P (Q.add Int.one)).elim
    (fun e => Eq.subst (motive := fun u => Int.zero.le (p.add ((p.add q).neg.mul u))) e.symm
      (show zz.NonnegAt vars (e0.add (n.mul e2)) from
        Z.nonnegAt_of (Z.nonnegAt_add low (Z.nonnegAt_mul more capP)) Omega.rfl))
    (fun e => Eq.subst (motive := fun u => Int.zero.le (p.add ((p.add q).neg.mul u))) e.symm
      (show zz.NonnegAt vars (e0.add (n.mul (e3.add Expr.one))) from
        Z.nonnegAt_of (Z.nonnegAt_add high (Z.nonnegAt_mul more capQ)) Omega.rfl))

private theorem facets_test_nonneg (law : o.Laws) {P Q : Int} (hP : Int.zero.le P)
    (hQ : Int.zero.le Q) {x y : A} (hd : o.le y x)
    (f : GramFacets o x y (zz.min P Q) (zz.min P (Q.add Int.one)) (zz.min Q (P.add Int.one)))
    (p q h : Int) (hp : (zz.abs p).le P) (hq : (zz.abs q).le Q) (hh : Int.zero.le h) :
    GramTest o x y p q h :=
  have bp := Z.abs_le_iff.mp hp
  have bq := Z.abs_le_iff.mp hq
  let pq := Variables.cons p (.cons q (.cons (zz.min P Q) (.cons (zz.min P (Q.add Int.one))
    (.cons (zz.min Q (P.add Int.one)) (.cons h (.nil intRing))))))
  have flip : ∀ {a b : Int}, a.neg.le b → b.neg.le a := fun {a b} k =>
    Eq.subst (motive := b.neg.le) (Int.neg_neg a) (Z.neg_le_neg k)
  have step : zz.NonnegAt pq (e5.mul (e5.sub Expr.one)) :=
    (Z.eqv_or_not h Int.zero).elim
      (fun e => Z.nonnegAt_of_zero (Z.zeroAt_mul (show zz.ZeroAt pq e5 from e) _))
      (fun e => Z.nonnegAt_mul hh (Z.sub_nonneg_iff.mpr
        (show Int.one.le h from Int.not_le.mp (fun k => e (Int.le_antisymm k hh)))))
  gram_core law hd f.left f.right.left f.right.right (law.intCast_nonneg_iff.mpr hh)
    (law.nonnegAt_intCast step)
    ((Int.lt_trichotomy (p.add q) Int.zero).elim
      (fun neg =>
        have below : zz.NonnegAt pq (Expr.zero.sub ((e0.add e1).add Expr.one)) :=
          Z.sub_nonneg_iff.mpr (show ((p.add q).add Int.one).le Int.zero from neg)
        have one : Int.one.le (p.add q).neg := Z.sub_nonneg_iff.mp
          (show zz.NonnegAt pq ((e0.add e1).neg.sub Expr.one) from Z.nonnegAt_of below Omega.rfl)
        Or.inr (Or.inl (And.intro
          (law.nonnegAt_intCast (show zz.NonnegAt pq (e0.add e1).neg from
            Int.le_trans Z.zero_le_one one))
          (law.nonnegAt_intCast (show zz.NonnegAt pq (e0.add ((e0.add e1).neg.mul e3)) from
            scaled_cap hP hQ bp.left bq.right one)))))
      (fun c => c.elim
        (fun zero =>
          have cap : zz.NonnegAt pq (e2.sub e0.neg) := Z.sub_nonneg_iff.mpr
            (Z.le_min (flip bp.left)
              (Int.le_trans (Int.le_of_eq (Int.neg_eq_of_add_eq_zero zero)) bq.right))
          Or.inl (And.intro
            (law.ring.trans (law.ring.symm (law.ring.intCast_add p q))
              (Eq.subst (motive := fun s => o.ring.eqv (o.ring.intCast s) o.ring.zero) zero.symm
                (law.ring.refl _)))
            (law.nonnegAt_intCast (show zz.NonnegAt pq (e0.add e2) from
              Z.nonnegAt_of cap Omega.rfl))))
        (fun pos =>
          have above : zz.NonnegAt pq ((e0.add e1).sub Expr.one) :=
            Z.sub_nonneg_iff.mpr (show Int.one.le (p.add q) from pos)
          have one : Int.one.le (q.neg.add p.neg).neg := Z.sub_nonneg_iff.mp
            (show zz.NonnegAt pq ((e1.neg.add e0.neg).neg.sub Expr.one) from
              Z.nonnegAt_of above Omega.rfl)
          have scaled : zz.NonnegAt pq (e1.neg.add ((e1.neg.add e0.neg).neg.mul e4)) :=
            scaled_cap hQ hP (Z.neg_le_neg bq.right) (flip bp.left) one
          Or.inr (Or.inr (And.intro
            (law.nonnegAt_intCast (show zz.NonnegAt pq (e0.add e1) from
              Int.le_trans Z.zero_le_one (show Int.one.le (p.add q) from pos)))
            (law.nonnegAt_intCast (show zz.NonnegAt pq (((e0.add e1).mul e4).sub e1) from
              Z.nonnegAt_of scaled Omega.rfl)))))))

private theorem flip_test (law : o.Laws) {x y : A} {p q h : Int}
    (g : GramTest o x y p.neg q.neg h.neg) : GramTest o x y p q h :=
  let R := law.ring
  let vars := Variables.cons x (.cons y (.cons (o.ring.intCast p) (.cons (o.ring.intCast q)
    (.cons (o.ring.intCast h) (.nil o.ring)))))
  have t : o.NonnegAt vars (gramValue exprRing e0 e1 e2.neg e3.neg e4.neg) :=
    law.le_congr (R.refl _) (gramValue_congr R (R.intCast_neg p) (R.intCast_neg q)
      (R.intCast_neg h)) g
  show o.NonnegAt vars (gramValue exprRing e0 e1 e2 e3 e4) from law.nonnegAt_of t Omega.rfl

private theorem abs_neg_le {p P : Int} (h : (zz.abs p).le P) : (zz.abs p.neg).le P :=
  have b := Z.abs_le_iff.mp h
  Z.abs_le_iff.mpr (And.intro (Z.neg_le_neg b.right)
    (Eq.subst (motive := p.neg.le) (Int.neg_neg P) (Z.neg_le_neg b.left)))

private theorem facets_test (law : o.Laws) {P Q : Int} (hP : Int.zero.le P)
    (hQ : Int.zero.le Q) {x y : A} (hd : o.le y x)
    (f : GramFacets o x y (zz.min P Q) (zz.min P (Q.add Int.one)) (zz.min Q (P.add Int.one)))
    (p q h : Int) (hp : (zz.abs p).le P) (hq : (zz.abs q).le Q) : GramTest o x y p q h :=
  (Int.le_total Int.zero h).elim (facets_test_nonneg law hP hQ hd f p q h hp hq)
    (fun k => flip_test law (facets_test_nonneg law hP hQ hd f p.neg q.neg h.neg
      (abs_neg_le hp) (abs_neg_le hq) (Z.neg_nonneg k)))

/-! ### The three detecting weights -/

private theorem test_facets (law : o.Laws) {P Q : Int} (hP : Int.zero.le P) (hQ : Int.zero.le Q)
    (hPQ : Int.one.le (P.add Q)) {x y : A}
    (tests : ∀ p q : Int, (zz.abs p).le P → (zz.abs q).le Q → GramTest o x y p q Int.one) :
    GramFacets o x y (zz.min P Q) (zz.min P (Q.add Int.one)) (zz.min Q (P.add Int.one)) :=
  let R := law.ring
  let t := zz.min P Q
  let u := zz.min P (Q.add Int.one)
  let v := zz.min Q (P.add Int.one)
  let vars := Variables.cons x (.cons y (.cons (o.ring.intCast t) (.cons (o.ring.intCast u)
    (.cons (o.ring.intCast v) (.nil o.ring)))))
  have up : ∀ {a : Int}, Int.zero.le a → Int.zero.le (a.add Int.one) := fun h =>
    Z.add_nonneg h Z.zero_le_one
  have nonneg_abs : ∀ {a b : Int}, Int.zero.le a → a.le b → (zz.abs a).le b := fun ha hb =>
    Z.abs_le_iff.mpr (And.intro
      (Int.le_trans (Z.neg_le_neg (Int.le_trans ha hb)) ha) hb)
  have ht : Int.zero.le t := Z.le_min hP hQ
  have hu : Int.zero.le u := Z.le_min hP (up hQ)
  have hv : Int.zero.le v := Z.le_min hQ (up hP)
  have less : ∀ {M N : Int}, Int.zero.le N → Int.one.le (M.add N) →
      (zz.abs ((zz.min M (N.add Int.one)).sub Int.one)).le N := fun {M N} hN hMN =>
    let w := zz.min M (N.add Int.one)
    let ints := Variables.cons M (.cons N (.cons w (.nil intRing)))
    have top : zz.NonnegAt ints ((e1.add Expr.one).sub e2) :=
      Z.sub_nonneg_iff.mpr (Z.min_le_right M (N.add Int.one))
    have total : zz.NonnegAt ints ((e0.add e1).sub Expr.one) := Z.sub_nonneg_iff.mpr hMN
    have baseN : zz.NonnegAt ints e1 := hN
    have low : zz.NonnegAt ints ((e1.add e2).sub Expr.one) :=
      (min_cases M (N.add Int.one)).elim
        (fun e => Eq.subst (motive := fun s => Int.zero.le ((N.add s).sub Int.one)) e.symm
          (show zz.NonnegAt ints ((e1.add e0).sub Expr.one) from Z.nonnegAt_of total Omega.rfl))
        (fun e => Eq.subst (motive := fun s => Int.zero.le ((N.add s).sub Int.one)) e.symm
          (show zz.NonnegAt ints ((e1.add (e1.add Expr.one)).sub Expr.one) from
            Z.nonnegAt_of (Z.nonnegAt_add baseN baseN) Omega.rfl))
    Z.abs_le_iff.mpr (And.intro
      (Z.sub_nonneg_iff.mp (show zz.NonnegAt ints ((e2.sub Expr.one).sub e1.neg) from
        Z.nonnegAt_of low Omega.rfl))
      (Z.sub_nonneg_iff.mp (show zz.NonnegAt ints (e1.sub (e2.sub Expr.one)) from
        Z.nonnegAt_of top Omega.rfl)))
  have minus : ∀ a : Int, o.ring.eqv (o.ring.intCast (a.sub Int.one))
      (o.ring.sub (o.ring.intCast a) o.ring.one) := fun a =>
    R.trans (R.intCast_sub a Int.one) (R.sub_congr (R.refl _) R.intCast_one)
  have flipped : ∀ a : Int, o.ring.eqv (o.ring.intCast (a.sub Int.one).neg)
      (o.ring.neg (o.ring.sub (o.ring.intCast a) o.ring.one)) := fun a =>
    R.trans (R.intCast_neg _) (R.neg_congr (minus a))
  have half : ∀ {e : Expr}, o.NonnegAt vars (Expr.two.mul e) → o.NonnegAt vars e := fun g =>
    law.nonnegAt_cancel law.posAt_two g
  have first : o.NonnegAt vars (gramValue exprRing e0 e1 e2.neg e2 Expr.one) :=
    law.le_congr (R.refl _) (gramValue_congr R (R.intCast_neg t) (R.refl _) R.intCast_one)
      (tests t.neg t (abs_neg_le (nonneg_abs ht (Z.min_le_left P Q)))
        (nonneg_abs ht (Z.min_le_right P Q)))
  have second : o.NonnegAt vars (gramValue exprRing e0 e1 e3.neg (e3.sub Expr.one) Expr.one) :=
    law.le_congr (R.refl _) (gramValue_congr R (R.intCast_neg u) (minus u) R.intCast_one)
      (tests u.neg (u.sub Int.one) (abs_neg_le (nonneg_abs hu (Z.min_le_left P (Q.add Int.one))))
        (less hQ hPQ))
  have third : o.NonnegAt vars (gramValue exprRing e0 e1 (e4.sub Expr.one).neg e4 Expr.one) :=
    law.le_congr (R.refl _) (gramValue_congr R (flipped v) (R.refl _) R.intCast_one)
      (tests (v.sub Int.one).neg v
        (abs_neg_le (less hP (Eq.subst (motive := Int.one.le) (Int.add_comm P Q) hPQ)))
        (nonneg_abs hv (Z.min_le_left Q (P.add Int.one))))
  let d := e0.sub e1
  And.intro (law.le_of_nonnegAt (vars := vars) (a := (Expr.two.mul e2).mul d) (b := Expr.one)
      (law.nonnegAt_of first Omega.rfl))
    (And.intro
      (law.le_of_nonnegAt (vars := vars) (a := e3.mul d) (b := Expr.one.sub e1)
        (half (law.nonnegAt_of second Omega.rfl)))
      (law.le_of_nonnegAt (vars := vars) (a := e4.mul d) (b := Expr.one.add e0)
        (half (law.nonnegAt_of third Omega.rfl))))

/-- In a linearly ordered commutative ring, let `y ≤ x` and let the caps `P` and `Q` be nonnegative
integers with `P + Q ≥ 1`. The form `(p + q)² + h² + 2 h (p x + q y)` is nonnegative for all
integers `p`, `q`, `h` with `|p| ≤ P` and `|q| ≤ Q` exactly when `2 min(P, Q) (x - y) ≤ 1`,
`min(P, Q + 1) (x - y) ≤ 1 - y` and `min(Q, P + 1) (x - y) ≤ 1 + x`.
The carrier `A` lies in `Type`, not in an arbitrary universe. -/
theorem integer_gram_unequal_cap_nonneg_iff (law : o.Laws) (P Q : Int) (hP : Int.zero.le P)
    (hQ : Int.zero.le Q) (hPQ : Int.one.le (P.add Q)) {x y : A} (hyx : o.le y x) :
    Iff (∀ p q h : Int, (intOrdered.abs p).le P → (intOrdered.abs q).le Q →
        o.le o.ring.zero
          (gramValue o.ring x y (o.ring.intCast p) (o.ring.intCast q) (o.ring.intCast h)))
      (And (o.le (o.ring.mul (o.ring.mul o.ring.two (o.ring.intCast (intOrdered.min P Q)))
            (o.ring.sub x y)) o.ring.one)
        (And (o.le (o.ring.mul (o.ring.intCast (intOrdered.min P (Q.add Int.one)))
              (o.ring.sub x y)) (o.ring.sub o.ring.one y))
          (o.le (o.ring.mul (o.ring.intCast (intOrdered.min Q (P.add Int.one)))
              (o.ring.sub x y)) (o.ring.add o.ring.one x)))) :=
  Iff.intro (fun g => test_facets law hP hQ hPQ (fun p q => g p q Int.one))
    (fun f => facets_test law hP hQ hyx f)

private theorem swap_test (law : o.Laws) {a b : A} {p q h : Int} (g : GramTest o a b p q h) :
    GramTest o b a q p h :=
  let vars := Variables.cons a (.cons b (.cons (o.ring.intCast p) (.cons (o.ring.intCast q)
    (.cons (o.ring.intCast h) (.nil o.ring)))))
  have t : o.NonnegAt vars (gramValue exprRing e0 e1 e2 e3 e4) := g
  show o.NonnegAt vars (gramValue exprRing e1 e0 e3 e2 e4) from law.nonnegAt_of t Omega.rfl

/-- The three inequalities of a common cap `B`, for a gap `d` between a lower reading `m` and an
upper reading `M`. -/
private def CapFacets (o : OrderedRingOps A relation) (B : Int) (d m M : A) : Prop :=
  And (o.le (o.ring.mul (o.ring.mul o.ring.two (o.ring.intCast B)) d) o.ring.one)
    (And (o.le (o.ring.mul (o.ring.intCast B) d) (o.ring.sub o.ring.one m))
      (o.le (o.ring.mul (o.ring.intCast B) d) (o.ring.add o.ring.one M)))

private theorem capFacets_congr (law : o.Laws) {B : Int} {d m M d' m' M' : A}
    (hd : o.ring.eqv d d') (hm : o.ring.eqv m m') (hM : o.ring.eqv M M')
    (f : CapFacets o B d m M) : CapFacets o B d' m' M' :=
  let R := law.ring
  And.intro (law.le_congr (R.mul_congr (R.refl _) hd) (R.refl _) f.left)
    (And.intro (law.le_congr (R.mul_congr (R.refl _) hd) (R.sub_congr (R.refl _) hm) f.right.left)
      (law.le_congr (R.mul_congr (R.refl _) hd) (R.add_congr (R.refl _) hM) f.right.right))

private theorem capFacets_iff (law : o.Laws) {B : Int} (hB : Int.zero.lt B) {x y : A}
    (hyx : o.le y x) :
    Iff (∀ p q h : Int, (zz.abs p).le B → (zz.abs q).le B → (zz.abs h).le B →
        GramTest o x y p q h)
      (CapFacets o B (o.ring.sub x y) y x) :=
  have hB0 : Int.zero.le B := Int.le_of_lt hB
  have same : Eq (zz.min B B) B := Z.min_eqv_left (Int.le_refl B)
  have next : Eq (zz.min B (B.add Int.one)) B := Z.min_eqv_left (Int.le_of_lt (Int.lt_succ B))
  have one : (zz.abs Int.one).le B :=
    Eq.subst (motive := fun a : Int => a.le B) (Z.abs_of_nonneg Z.zero_le_one).symm hB
  have shape : Eq (GramFacets o x y (zz.min B B) (zz.min B (B.add Int.one))
      (zz.min B (B.add Int.one))) (CapFacets o B (o.ring.sub x y) y x) :=
    (congrArg (fun t => GramFacets o x y t (zz.min B (B.add Int.one)) (zz.min B (B.add Int.one)))
      same).trans (congrArg (fun u => GramFacets o x y B u u) next)
  Iff.intro
    (fun g => Eq.subst (motive := fun P : Prop => P) shape
      (test_facets law hB0 hB0 (Int.le_trans hB (Int.le_trans (Int.le_of_eq (Int.add_zero B).symm)
        (Int.add_le_add_left hB0 B))) (fun p q hp hq => g p q Int.one hp hq one)))
    (fun f p q h hp hq _ => facets_test law hB0 hB0 hyx
      (Eq.subst (motive := fun P : Prop => P) shape.symm f) p q h hp hq)

private theorem capFacets_readings (law : o.Laws) (B : Int) (a b : A) :
    Or (And (o.le b a) (Iff (CapFacets o B (o.ring.sub a b) b a)
        (CapFacets o B (o.abs (o.ring.sub a b)) (o.min a b) (o.max a b))))
      (And (o.le a b) (Iff (CapFacets o B (o.ring.sub b a) a b)
        (CapFacets o B (o.abs (o.ring.sub a b)) (o.min a b) (o.max a b)))) :=
  let R := law.ring
  let vars := Variables.cons a (.cons b (.nil o.ring))
  have turn : o.ring.eqv (o.ring.neg (o.ring.sub a b)) (o.ring.sub b a) :=
    law.eval_eqv (vars := vars) (e0.sub e1).neg (e1.sub e0) Omega.rfl
  (law.le_total b a).elim
    (fun h =>
      have gap := law.abs_of_nonneg (law.sub_nonneg_iff.mpr h)
      Or.inl (And.intro h (Iff.intro
        (capFacets_congr law (R.symm gap) (R.symm (law.min_eqv_right h))
          (R.symm (law.max_eqv_left h)))
        (capFacets_congr law gap (law.min_eqv_right h) (law.max_eqv_left h)))))
    (fun h =>
      have low : o.le (o.ring.sub a b) o.ring.zero :=
        law.le_congr (R.trans (R.neg_congr (R.symm turn)) (R.neg_neg _)) R.neg_zero
          (law.neg_le_neg (law.sub_nonneg_iff.mpr h))
      have gap := R.trans (law.abs_of_nonpos low) turn
      Or.inr (And.intro h (Iff.intro
        (capFacets_congr law (R.symm gap) (R.symm (law.min_eqv_left h))
          (R.symm (law.max_eqv_right h)))
        (capFacets_congr law gap (law.min_eqv_left h) (law.max_eqv_right h)))))

/-- In a linearly ordered commutative ring, for a positive integer cap `B` and arbitrary readings
`a` and `b`, the form `(p + q)² + h² + 2 h (p a + q b)` is nonnegative for all integers `p`, `q`,
`h` of absolute value at most `B` exactly when `2 B |a - b| ≤ 1`, `B |a - b| ≤ 1 - min(a, b)` and
`B |a - b| ≤ 1 + max(a, b)`. The carrier `A` lies in `Type`, not in an arbitrary universe. -/
theorem integer_gram_nonneg_iff (law : o.Laws) (B : Int) (hB : Int.zero.lt B) (a b : A) :
    Iff (∀ p q h : Int, (intOrdered.abs p).le B → (intOrdered.abs q).le B →
        (intOrdered.abs h).le B → o.le o.ring.zero
          (gramValue o.ring a b (o.ring.intCast p) (o.ring.intCast q) (o.ring.intCast h)))
      (And (o.le (o.ring.mul (o.ring.mul o.ring.two (o.ring.intCast B))
            (o.abs (o.ring.sub a b))) o.ring.one)
        (And (o.le (o.ring.mul (o.ring.intCast B) (o.abs (o.ring.sub a b)))
            (o.ring.sub o.ring.one (o.min a b)))
          (o.le (o.ring.mul (o.ring.intCast B) (o.abs (o.ring.sub a b)))
            (o.ring.add o.ring.one (o.max a b))))) :=
  (capFacets_readings law B a b).elim
    (fun c => (capFacets_iff law hB c.left).trans c.right)
    (fun c => Iff.trans (Iff.intro
        (fun g p q h hp hq hh => swap_test law (g q p h hq hp hh))
        (fun g p q h hp hq hh => swap_test law (g q p h hq hp hh)))
      ((capFacets_iff law hB c.left).trans c.right))

/-- In a linearly ordered commutative ring, for a positive integer cap `B`, two readings between
zero and one with `|a - b| = d` that keep the form `(p + q)² + h² + 2 h (p a + q b)` nonnegative for
all integers `p`, `q`, `h` of absolute value at most `B` exist exactly when `0 ≤ d` and
`2 B d ≤ 1`. The carrier `A` lies in `Type`, not in an arbitrary universe. -/
theorem exists_integer_gram_gap_iff (law : o.Laws) (B : Int) (hB : Int.zero.lt B) (d : A) :
    Iff (Exists fun a : A => Exists fun b : A =>
        And (And (o.le o.ring.zero a) (o.le a o.ring.one))
          (And (And (o.le o.ring.zero b) (o.le b o.ring.one))
            (And (o.ring.eqv (o.abs (o.ring.sub a b)) d)
              (∀ p q h : Int, (intOrdered.abs p).le B → (intOrdered.abs q).le B →
                (intOrdered.abs h).le B → o.le o.ring.zero (gramValue o.ring a b
                  (o.ring.intCast p) (o.ring.intCast q) (o.ring.intCast h))))))
      (And (o.le o.ring.zero d)
        (o.le (o.ring.mul (o.ring.mul o.ring.two (o.ring.intCast B)) d) o.ring.one)) :=
  let R := law.ring
  Iff.intro
    (fun ⟨a, b, _, _, gap, tests⟩ => And.intro
      (law.le_congr (R.refl _) gap (law.abs_nonneg _))
      (law.le_congr (R.mul_congr (R.refl _) gap) (R.refl _)
        ((integer_gram_nonneg_iff law B hB a b).mp tests).left))
    (fun f =>
      let vars := Variables.cons d (.cons (o.ring.intCast B) (.nil o.ring))
      have nonneg : o.NonnegAt vars e0 := f.left
      have bound : o.NonnegAt vars (Expr.one.sub ((Expr.two.mul e1).mul e0)) :=
        law.sub_nonneg_iff.mpr f.right
      have cap : o.NonnegAt vars (e1.sub Expr.one) := law.sub_nonneg_iff.mpr
        (law.le_congr R.intCast_one (R.refl _) (law.intCast_le_iff.mpr hB))
      have capped : o.NonnegAt vars (e1.mul e0) :=
        law.nonnegAt_of (law.nonnegAt_add (law.nonnegAt_mul cap nonneg) nonneg) Omega.rfl
      have small : o.NonnegAt vars (Expr.one.sub (e1.mul e0)) :=
        law.nonnegAt_of (law.nonnegAt_add bound capped) Omega.rfl
      have unit : o.NonnegAt vars (Expr.one.sub e0) :=
        law.nonnegAt_of (law.nonnegAt_add small (law.nonnegAt_mul cap nonneg)) Omega.rfl
      have facets : CapFacets o B (o.ring.sub d o.ring.zero) o.ring.zero d :=
        And.intro (law.le_of_nonnegAt (vars := vars) (a := (Expr.two.mul e1).mul (e0.sub .zero))
            (b := Expr.one) (law.nonnegAt_of bound Omega.rfl))
          (And.intro (law.le_of_nonnegAt (vars := vars) (a := e1.mul (e0.sub .zero))
              (b := Expr.one.sub .zero) (law.nonnegAt_of small Omega.rfl))
            (law.le_of_nonnegAt (vars := vars) (a := e1.mul (e0.sub .zero))
              (b := Expr.one.add e0) (law.nonnegAt_of (law.nonnegAt_add small nonneg) Omega.rfl)))
      Exists.intro d (Exists.intro o.ring.zero (And.intro
        (And.intro f.left (law.sub_nonneg_iff.mp unit))
        (And.intro (And.intro (law.le_refl _) law.zero_le_one)
          (And.intro
            (R.trans (law.abs_of_nonneg (law.sub_nonneg_iff.mpr f.left))
              (R.trans (R.add_congr (R.refl d) R.neg_zero) (R.add_zero d)))
            ((capFacets_iff law hB f.left).mpr facets))))))

/-- At cap zero both criteria fail in every linearly ordered commutative ring: at the equal readings
`a = b = 2` the form is nonnegative for all integers `h` when `p = q = 0`, while the second
inequality would require `2 ≤ 1`. -/
theorem integer_gram_cap_zero (law : o.Laws) :
    And (∀ p q h : Int, (intOrdered.abs p).le Int.zero → (intOrdered.abs q).le Int.zero →
        o.le o.ring.zero (gramValue o.ring o.ring.two o.ring.two
          (o.ring.intCast p) (o.ring.intCast q) (o.ring.intCast h)))
      (And (Not (o.le (o.ring.mul (o.ring.intCast Int.zero)
            (o.abs (o.ring.sub o.ring.two o.ring.two)))
          (o.ring.sub o.ring.one (o.min o.ring.two o.ring.two))))
        (Not (o.le (o.ring.mul (o.ring.intCast (intOrdered.min Int.zero (Int.zero.add Int.one)))
            (o.ring.sub o.ring.two o.ring.two)) (o.ring.sub o.ring.one o.ring.two)))) :=
  let R := law.ring
  let none := Variables.nil o.ring
  have low : Not (o.le o.ring.zero (o.ring.sub o.ring.one o.ring.two)) := fun k =>
    law.posAt_absurd (vars := none) law.posAt_one
      (law.nonnegAt_of (a := Expr.one.sub .two) k Omega.rfl)
  have zero_of : ∀ p : Int, (zz.abs p).le Int.zero → Eq p Int.zero := fun _ hp =>
    have b := Z.abs_le_iff.mp hp
    Int.le_antisymm b.right b.left
  And.intro
    (fun p q h hp hq =>
      let vars := Variables.cons (o.ring.intCast h) none
      Eq.subst (motive := fun p => GramTest o o.ring.two o.ring.two p q h) (zero_of p hp).symm
        (Eq.subst (motive := fun q => GramTest o o.ring.two o.ring.two Int.zero q h)
          (zero_of q hq).symm
          (show o.NonnegAt vars (gramValue exprRing .two .two .zero .zero e0) from
            law.nonnegAt_of (law.nonnegAt_square e0) Omega.rfl)))
    (And.intro
      (fun k => low (law.le_congr (R.zero_mul _)
        (R.sub_congr (R.refl _) (law.min_eqv_left (law.le_refl _))) k))
      (fun k => low (law.le_congr (R.zero_mul _) (R.refl _) k)))

end Omega.OrderedRingOps
