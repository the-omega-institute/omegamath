/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.QuadraticExt.Discriminant
public import OmegaMath.Algebra.QuadraticExt.OrderClassification
public import OmegaMath.Arithmetic.Euclidean.SquareObstruction

/-!
Omega original.

Elements of finite order in a quadratic algebra over a field in which the integers are integrally
closed. The discriminant `D = b² + 4c` decides which orders occur, and when `-D` or `-3D` is a
nonzero square the elements of finite order are listed explicitly.
-/

noncomputable section

@[expose] public section

namespace Omega.QuadPoly

open Polynomial

variable {A : Type} {rel : A → A → Prop} {b c : A}

section Squares

variable {r : CommRingOps A rel} (law : r.Laws) (closed : r.IntegersClosed)
include law closed

/-- An element whose square is an integer is an integer. -/
private theorem int_root {n : Int} {x : A} (h : r.eqv (r.square x) (r.intCast n)) :
    Exists fun m : Int => And (r.eqv x (r.intCast m)) (Eq (m.mul m) n) :=
  let a : Nat → Int := fun i => Nat.rec (motive := fun _ => Int) n.neg (fun _ _ => Int.zero) i
  have hx : r.eqv (r.monicValue a 2 x) r.zero :=
    law.trans (law.add_congr (law.refl _) (law.add_congr (law.add_congr (law.refl r.zero)
        (law.mul_congr (law.intCast_neg n) (law.refl _))) (law.refl _)))
      (proveOf law (.cons x (.cons (r.intCast n) (.nil r)))
        ((e0.mul (e0.mul .one)).add
          ((Expr.zero.add (e1.neg.mul .one)).add (Expr.zero.mul (e0.mul .one))))
        .zero .one e0.square e1 h rfl)
  (closed.root a 2 x hx).elim fun m hm => Exists.intro m (And.intro hm (closed.injective law
    (law.trans (law.intCast_mul m m) (law.trans (law.symm (law.mul_congr hm hm)) h))))

/-- An integer that is a square in the ring is the square of an integer. -/
private theorem int_square {n : Int} {x : A} (h : r.eqv (r.square x) (r.intCast n)) :
    Exists fun m : Int => Eq (m.mul m) n :=
  (int_root law closed h).elim fun m hm => Exists.intro m hm.right

/-- Two elements with the same square agree up to sign when one of them is a natural number. The
sign is read from the integer that the other element must be. -/
private theorem eq_or_eq_neg {x : A} (n : Nat)
    (h : r.eqv (r.square x) (r.square (r.natCast n))) :
    Or (r.eqv x (r.natCast n)) (r.eqv x (r.neg (r.natCast n))) :=
  let k := Int.ofNat n
  (int_root law closed (law.trans h (law.symm (law.intCast_mul k k)))).elim fun m hm =>
    have size : Eq m.natAbs n :=
      Nat.mul_self_inj.mp (Int.ofNat_inj.mp (Int.natAbs_mul_self.trans hm.right))
    let cast {j : Int} (e : Eq m j) : r.eqv x (r.intCast j) :=
      Eq.subst (motive := fun j => r.eqv x (r.intCast j)) e hm.left
    (Int.natAbs_eq m).elim
      (fun e => Or.inl (cast (e.trans (congrArg Int.ofNat size))))
      (fun e => Or.inr (law.trans (cast (e.trans (congrArg (fun t => (Int.ofNat t).neg) size)))
        (law.intCast_neg k)))

omit law closed in
private theorem int_not_square_neg (n : Nat) : Not (Exists fun m : Int =>
    Eq (m.mul m) (Int.negSucc n)) := fun h => h.elim fun m hm =>
  Int.not_nonneg_negSucc n (Eq.subst (motive := Int.NonNeg) hm (Int.square_nonneg m))

omit law closed in
private theorem int_not_three_mul_square {n : Nat} (hn : Not (Eq n Nat.zero)) :
    Not (Exists fun m : Int => Eq (m.mul m) (Int.ofNat ((3 : Nat).mul (n.mul n)))) :=
  fun h => h.elim fun m hm => Arithmetic.no_square_eq_three_mul_square m.natAbs n hn
    (Int.ofNat_inj.mp (Int.natAbs_mul_self.trans hm))

end Squares

private def threeE : Expr := Expr.two.add .one
private def tE (b x y : Expr) : Expr := (x.add x).add (b.mul y)

/-- `D y² = T² - 4N` for the coefficient `y` of the generator. -/
private theorem discriminant_mul_square {r : CommRingOps A rel} (law : r.Laws)
    (z : QuadPoly A b c) {t n : A} (hn : r.eqv (norm r z) n) (ht : r.eqv (trace r z) t) :
    r.eqv (r.mul (discriminant r b c) (r.square z.linear))
      (r.sub (r.square t) (r.mul (r.square r.two) n)) :=
  law.trans (discriminant_mul_linear_square r law z)
    (law.sub_congr (law.mul_congr ht ht) (law.mul_congr (law.refl _) hn))

variable {f : FieldOps A rel} (law : f.Laws)
include law

/-- An element whose `D y²` is a nonzero value `e`, with `m e` a square, makes `m D` a square. -/
private theorem square_of_element {y m e k : A}
    (hy : f.ring.eqv (f.ring.mul (discriminant f.ring b c) (f.ring.square y)) e)
    (hk : f.ring.eqv (f.ring.square k) (f.ring.mul m e))
    (he : Not (f.ring.eqv e f.ring.zero)) (hk0 : Not (f.ring.eqv k f.ring.zero)) :
    Exists fun s => And (Not (f.ring.eqv s f.ring.zero))
      (f.ring.eqv (f.ring.square s) (f.ring.mul m (discriminant f.ring b c))) :=
  let R := law.ring
  let D := discriminant f.ring b c
  have y0 : Not (f.ring.eqv y f.ring.zero) := fun h => he
    (R.trans (R.symm hy) (proveOf R (.cons D (.cons y (.nil f.ring))) (e0.mul e1.square) .zero
      (e0.mul e1) e1 .zero h rfl))
  let i := f.inv y
  let vars : Variables A := .cons D (.cons y (.cons m (.cons e (.cons k (.cons i (.nil f.ring))))))
  Exists.intro (f.ring.mul k i) (And.intro (law.mul_ne_zero hk0 (law.inv_ne_zero y0))
    (R.trans (proveOf₂ R vars (e4.mul e5).square ((e2.mul (e0.mul e1.square)).mul e5.square)
        e5.square e4.square (e2.mul e3) (e2.mul e5.square).neg (e0.mul e1.square) e3 hk hy rfl)
      (proveOf R vars ((e2.mul (e0.mul e1.square)).mul e5.square) (e2.mul e0)
        ((e2.mul e0).mul ((e1.mul e5).add .one)) (e1.mul e5) .one (law.mul_inv y0) rfl)))

/-- Halving: over a field with `2 ≠ 0` and `s² = m D`, there is an element of prescribed norm `n`
and trace `t` whenever `m (t² - 4n)` is a square. -/
private theorem element_of_square {s m t n k : A} (h2 : Not (f.ring.eqv f.ring.two f.ring.zero))
    (hm : Not (f.ring.eqv m f.ring.zero)) (hs : Not (f.ring.eqv s f.ring.zero))
    (hsq : f.ring.eqv (f.ring.square s) (f.ring.mul m (discriminant f.ring b c)))
    (hk : f.ring.eqv (f.ring.square k) (f.ring.mul m
      (f.ring.sub (f.ring.square t) (f.ring.mul (f.ring.square f.ring.two) n)))) :
    Exists fun z : QuadPoly A b c =>
      And (f.ring.eqv (norm f.ring z) n) (f.ring.eqv (trace f.ring z) t) :=
  let R := law.ring
  let D := discriminant f.ring b c
  let i := f.inv s
  let h := f.inv f.ring.two
  let y := f.ring.mul k i
  let x := f.ring.mul (f.ring.sub t (f.ring.mul b y)) h
  let z : QuadPoly A b c := pair x y
  have ht : f.ring.eqv (trace f.ring z) t :=
    proveOf R (.cons b (.cons t (.cons y (.cons h (.nil f.ring)))))
      (tE e0 ((e1.sub (e0.mul e2)).mul e3) e2) e1 (e1.sub (e0.mul e2)) (Expr.two.mul e3) .one
      (law.mul_inv h2) rfl
  let vars : Variables A :=
    .cons s (.cons m (.cons D (.cons k (.cons i (.cons t (.cons n (.nil f.ring)))))))
  have hy : f.ring.eqv (f.ring.mul D (f.ring.square y))
      (f.ring.sub (f.ring.square t) (f.ring.mul (f.ring.square f.ring.two) n)) :=
    law.mul_left_cancel hm
      (R.trans (proveOf₂ R vars (e1.mul (e2.mul (e3.mul e4).square)) (e3.square)
          (e3.mul e4).square.neg e0.square (e1.mul e2)
          (e3.square.mul ((e0.mul e4).add .one)) (e0.mul e4) .one hsq (law.mul_inv hs) rfl) hk)
  have identity := discriminant_mul_square R z (R.refl (norm f.ring z)) ht
  Exists.intro z (And.intro (law.mul_left_cancel (law.mul_ne_zero h2 h2)
    (proveOf₂ R (.cons (f.ring.mul D (f.ring.square y)) (.cons t (.cons n
        (.cons (norm f.ring z) (.nil f.ring)))))
      (Expr.two.square.mul e3) (Expr.two.square.mul e2) (Expr.neg .one) e0
      (e1.square.sub (Expr.two.square.mul e2)) .one e0
      (e1.square.sub (Expr.two.square.mul e3)) hy identity rfl)) ht)

variable (closed : f.ring.IntegersClosed)
include closed

omit closed in
private theorem neg_ne {x : A} (h : Not (f.ring.eqv x f.ring.zero)) :
    Not (f.ring.eqv (f.ring.neg x) f.ring.zero) := fun e =>
  let R := law.ring
  h (R.trans (R.symm (R.neg_neg x)) (R.trans (R.neg_congr e) R.neg_zero))

/-- The discriminant decides which orders occur over a field in which the integers are integrally
closed: an element of order 4 exists exactly when `-D` is a nonzero square, elements of order 3
and of order 6 exactly when `-3D` is, and an element of order 2 other than `-1` exactly when `D`
is. -/
theorem exists_orderOf_iff :
    And (Iff (Exists fun z : QuadPoly A b c => (ring f.ring).HasOrder z 4)
        (Exists fun s => And (Not (f.ring.eqv s f.ring.zero))
          (f.ring.eqv (f.ring.square s) (f.ring.neg (discriminant f.ring b c)))))
    (And (Iff (Exists fun z : QuadPoly A b c => (ring f.ring).HasOrder z 3)
        (Exists fun s => And (Not (f.ring.eqv s f.ring.zero))
          (f.ring.eqv (f.ring.square s) (f.ring.neg (f.ring.mul
            (f.ring.add f.ring.two f.ring.one) (discriminant f.ring b c))))))
    (And (Iff (Exists fun z : QuadPoly A b c => (ring f.ring).HasOrder z 6)
        (Exists fun s => And (Not (f.ring.eqv s f.ring.zero))
          (f.ring.eqv (f.ring.square s) (f.ring.neg (f.ring.mul
            (f.ring.add f.ring.two f.ring.one) (discriminant f.ring b c))))))
      (Iff (Exists fun z : QuadPoly A b c => And ((ring f.ring).HasOrder z 2)
          (Not (Equivalent f.ring z (neg f.ring (one f.ring)))))
        (Exists fun s => And (Not (f.ring.eqv s f.ring.zero))
          (f.ring.eqv (f.ring.square s) (discriminant f.ring b c)))))) :=
  let R := law.ring
  let D := discriminant f.ring b c
  let one' := f.ring.one
  let two' := f.ring.two
  let three' := f.ring.add two' one'
  have h2 := closed.two_ne_zero law.ring
  have h3 := closed.three_ne_zero law.ring
  let classes := fun z : QuadPoly A b c => orderOf_classification R closed
    (law.torsionFree closed) z
  let square_iff (m : A) (n t k : A) (hm : Not (f.ring.eqv m f.ring.zero))
      (hk0 : Not (f.ring.eqv k f.ring.zero))
      (he : Not (f.ring.eqv
        (f.ring.sub (f.ring.square t) (f.ring.mul (f.ring.square f.ring.two) n)) f.ring.zero))
      (hk : f.ring.eqv (f.ring.square k) (f.ring.mul m
        (f.ring.sub (f.ring.square t) (f.ring.mul (f.ring.square f.ring.two) n)))) :
      Iff (Exists fun z : QuadPoly A b c =>
          And (f.ring.eqv (norm f.ring z) n) (f.ring.eqv (trace f.ring z) t))
        (Exists fun s => And (Not (f.ring.eqv s f.ring.zero))
          (f.ring.eqv (f.ring.square s) (f.ring.mul m D))) :=
    Iff.intro
      (fun h => h.elim fun z hz => square_of_element law
        (discriminant_mul_square R z hz.left hz.right) hk he hk0)
      (fun h => h.elim fun _ hs => element_of_square law h2 hm hs.left hs.right hk)
  let transfer {p q : QuadPoly A b c → Prop} {u v : A} (hp : ∀ z, Iff (p z) (q z))
      (huv : f.ring.eqv u v)
      (h : Iff (Exists q) (Exists fun s => And (Not (f.ring.eqv s f.ring.zero))
        (f.ring.eqv (f.ring.square s) u))) :
      Iff (Exists p) (Exists fun s => And (Not (f.ring.eqv s f.ring.zero))
        (f.ring.eqv (f.ring.square s) v)) :=
    Iff.intro
      (fun e => e.elim fun z hz => (h.mp (Exists.intro z ((hp z).mp hz))).elim fun s hs =>
        Exists.intro s (And.intro hs.left (R.trans hs.right huv)))
      (fun e => e.elim fun s hs =>
        (h.mpr (Exists.intro s (And.intro hs.left (R.trans hs.right (R.symm huv))))).elim
          fun z hz => Exists.intro z ((hp z).mpr hz))
  let nonzero {u v : A} (huv : f.ring.eqv v u) (hu : Not (f.ring.eqv u f.ring.zero)) :
      Not (f.ring.eqv v f.ring.zero) := fun e => hu (R.trans (R.symm huv) e)
  let empty : Variables A := .nil f.ring
  let e₁ := Expr.neg Expr.one
  let four := Expr.two.square
  let value (t n : Expr) := t.square.sub (four.mul n)
  let three_case (t : A) (cert₁ : f.ring.eqv
        (f.ring.sub (f.ring.square t) (f.ring.mul (f.ring.square two') one'))
        (f.ring.neg three')) :=
    square_iff (f.ring.neg three') one' t three' (neg_ne law h3) h3
      (nonzero cert₁ (neg_ne law h3))
      (R.trans (prove f.ring R empty threeE.square (threeE.neg.mul threeE.neg) rfl)
        (R.mul_congr (R.refl _) (R.symm cert₁)))
  have scaled : f.ring.eqv (f.ring.mul (f.ring.neg three') D)
      (f.ring.neg (f.ring.mul three' D)) := R.neg_mul three' D
  And.intro
    (transfer (fun z => (classes z).right.right.left)
      (R.trans (R.neg_mul one' D) (R.neg_congr (R.one_mul D)))
      (square_iff (f.ring.neg one') one' f.ring.zero two' (neg_ne law law.one_ne_zero) h2
        (nonzero (prove f.ring R empty (value .zero .one) four.neg rfl)
          (neg_ne law (law.mul_ne_zero h2 h2)))
        (prove f.ring R empty four (e₁.mul (value .zero .one)) rfl)))
    (And.intro
      (transfer (fun z => (classes z).right.left) scaled
        (three_case (f.ring.neg one')
          (prove f.ring R empty (value e₁ .one) threeE.neg rfl)))
      (And.intro
        (transfer (fun z => (classes z).right.right.right.left) scaled
          (three_case one'
            (prove f.ring R empty (value .one .one) threeE.neg rfl)))
        (transfer
          (fun z => Iff.intro
            (fun h => ((classes z).left.mp h.left).elim (fun e => False.elim (h.right e))
              (fun e => e))
            (fun h => And.intro ((classes z).left.mpr (Or.inr h)) (fun e =>
              neg_ne law h2 (R.trans (R.symm (R.trans (trace_congr R e)
                (prove f.ring R (.cons b (.nil f.ring))
                  (tE e0 (Expr.neg .one) (Expr.neg .zero)) Expr.two.neg rfl))) h.right))))
          (R.one_mul D)
          (square_iff one' (f.ring.neg one') f.ring.zero two' law.one_ne_zero h2
            (nonzero (prove f.ring R empty (value .zero e₁) four rfl) (law.mul_ne_zero h2 h2))
            (prove f.ring R empty four (Expr.one.mul (value .zero e₁)) rfl)))))

omit closed in
private theorem scaled_square {s y m e : A}
    (hsq : f.ring.eqv (f.ring.square s) (f.ring.mul m (discriminant f.ring b c)))
    (hy : f.ring.eqv (f.ring.mul (discriminant f.ring b c) (f.ring.square y)) e) :
    f.ring.eqv (f.ring.square (f.ring.mul s y)) (f.ring.mul m e) :=
  proveOf₂ law.ring (.cons s (.cons y (.cons m (.cons e
      (.cons (discriminant f.ring b c) (.nil f.ring))))))
    (e0.mul e1).square (e2.mul e3) e1.square e0.square (e2.mul e4) e2 (e4.mul e1.square) e3
    hsq hy rfl

private theorem quotient_of_square {s y k : A} (n : Nat) (hn : f.ring.eqv (f.ring.natCast n) k)
    (hs : Not (f.ring.eqv s f.ring.zero))
    (h : f.ring.eqv (f.ring.square (f.ring.mul s y)) (f.ring.square k)) :
    Or (f.ring.eqv y (f.ring.mul k (f.inv s)))
      (f.ring.eqv y (f.ring.neg (f.ring.mul k (f.inv s)))) :=
  let R := law.ring
  let vars : Variables A := .cons s (.cons y (.cons k (.cons (f.inv s) (.nil f.ring))))
  (eq_or_eq_neg R closed n (R.trans h (R.symm (R.mul_congr hn hn)))).elim
    (fun g => Or.inl (proveOf₂ R vars e1 (e2.mul e3) e3 (e0.mul e1) e2 e1.neg
      (e0.mul e3) .one (R.trans g hn) (law.mul_inv hs) rfl))
    (fun g => Or.inr (proveOf₂ R vars e1 (e2.mul e3).neg e3 (e0.mul e1) e2.neg e1.neg
      (e0.mul e3) .one (R.trans g (R.neg_congr hn)) (law.mul_inv hs) rfl))

private theorem norm_eq_one {z : QuadPoly A b c} {t e : A}
    (ht : f.ring.eqv (f.ring.square (trace f.ring z)) t)
    (he : f.ring.eqv (f.ring.mul (discriminant f.ring b c) (f.ring.square z.linear)) e)
    (h : f.ring.eqv (f.ring.sub t e) (f.ring.square f.ring.two)) :
    f.ring.eqv (norm f.ring z) f.ring.one :=
  let R := law.ring
  let N := norm f.ring z
  let T := trace f.ring z
  let E := f.ring.mul (discriminant f.ring b c) (f.ring.square z.linear)
  have h2 := closed.two_ne_zero law.ring
  have identity := discriminant_mul_square R z (R.refl N) (R.refl T)
  law.mul_left_cancel (law.mul_ne_zero h2 h2)
    (R.trans (proveOf R (.cons E (.cons T (.cons N (.nil f.ring))))
        (Expr.two.square.mul e2) (e1.square.sub e0) .one e0
        (e1.square.sub (Expr.two.square.mul e2)) identity rfl)
      (R.trans (R.sub_congr ht he) (R.trans h (R.symm (R.mul_one _)))))

private theorem not_square_neg {x : A} (n : Nat)
    (h : f.ring.eqv (f.ring.square x) (f.ring.intCast (Int.negSucc n))) : False :=
  int_not_square_neg n (int_square law.ring closed h)

private theorem not_three_mul_square {x : A} {n : Nat} (hn : Not (Eq n Nat.zero))
    (h : f.ring.eqv (f.ring.square x) (f.ring.intCast (Int.ofNat ((3 : Nat).mul (n.mul n))))) :
    False :=
  int_not_three_mul_square hn (int_square law.ring closed h)

private def numeral (n : Nat) : Expr :=
  Nat.rec (motive := fun _ => Expr) .zero (fun _ e => e.add .one) n

/-- When `-D` is a nonzero square `s²`, the elements of finite order are `1`, `-1` and
`(2t - b)/s` with its negative. -/
theorem isOfFinOrder_iff_of_sq_eq_neg_discr {s : A}
    (hs : Not (f.ring.eqv s f.ring.zero))
    (hsq : f.ring.eqv (f.ring.square s) (f.ring.neg (discriminant f.ring b c)))
    (z : QuadPoly A b c) :
    Iff ((ring f.ring).IsOfFinOrder z)
      (Or (Equivalent f.ring z (one f.ring)) (Or (Equivalent f.ring z (neg f.ring (one f.ring)))
        (Or (Equivalent f.ring z (pair (f.ring.mul (f.ring.neg b) (f.inv s))
            (f.ring.mul f.ring.two (f.inv s))))
          (Equivalent f.ring z (neg f.ring (pair (f.ring.mul (f.ring.neg b) (f.inv s))
            (f.ring.mul f.ring.two (f.inv s)))))))) :=
  let R := law.ring
  let D := discriminant f.ring b c
  let i := f.inv s
  let j : QuadPoly A b c := pair (f.ring.mul (f.ring.neg b) i) (f.ring.mul f.ring.two i)
  let list := isOfFinOrder_iff R closed (law.torsionFree closed) z
  let empty : Variables A := .nil f.ring
  let e₁ := Expr.neg Expr.one
  let four := Expr.two.square
  let value (t n : Expr) := e₁.mul (t.square.sub (four.mul n))
  have hsq' : f.ring.eqv (f.ring.square s) (f.ring.mul (f.ring.neg f.ring.one) D) :=
    R.trans hsq (R.symm (R.trans (R.neg_mul f.ring.one D) (R.neg_congr (R.one_mul D))))
  have squares {n t : A} (hn : f.ring.eqv (norm f.ring z) n)
      (ht : f.ring.eqv (trace f.ring z) t) :=
    scaled_square law hsq' (discriminant_mul_square R z hn ht)
  have numeral_two : f.ring.eqv (f.ring.natCast 2) f.ring.two :=
    R.add_congr (R.zero_add f.ring.one) (R.refl f.ring.one)
  have traceJ : f.ring.eqv (trace f.ring j) f.ring.zero :=
    prove f.ring R (.cons b (.cons i (.nil f.ring)))
      (tE e0 (e0.neg.mul e1) (Expr.two.mul e1)) .zero rfl
  have normJ : f.ring.eqv (norm f.ring j) f.ring.one :=
    norm_eq_one law closed
      (R.trans (R.mul_congr traceJ traceJ) (R.mul_zero f.ring.zero))
      (proveOf₂ R (.cons s (.cons D (.cons i (.nil f.ring)))) (e1.mul (Expr.two.mul e2).square)
        four.neg (four.mul e2.square) e0.square e1.neg
        (four.mul ((e0.mul e2).add .one)).neg (e0.mul e2) .one hsq (law.mul_inv hs) rfl)
      (prove f.ring R empty (Expr.zero.sub four.neg) four rfl)
  Iff.intro
    (fun h => (list.mp h).elim Or.inl (Or.rec (fun e => Or.inr (Or.inl e))
      (Or.rec
        (fun e => False.elim (not_square_neg law closed 3
          (R.trans (squares e.left e.right)
            (prove f.ring R empty (value .zero e₁) (numeral 4).neg rfl))))
        (fun e => e.right.elim
          (fun t => False.elim (not_three_mul_square law closed (Nat.succ_ne_zero Nat.zero)
            (R.trans (squares e.left t) (prove f.ring R empty (value e₁ .one) (numeral 3) rfl))))
          (Or.rec
            (fun t =>
              let vars : Variables A :=
                .cons b (.cons z.scalar (.cons z.linear (.cons i (.nil f.ring))))
              Or.inr (Or.inr ((quotient_of_square law closed 2 numeral_two hs
                (R.trans (squares e.left t)
                  (prove f.ring R empty (value .zero .one) four rfl))).elim
                (fun hy => Or.inl (And.intro (law.mul_left_cancel (closed.two_ne_zero law.ring)
                  (proveOf₂ R vars (Expr.two.mul e1) (Expr.two.mul (e0.neg.mul e3)) .one
                    (tE e0 e1 e2) .zero e0.neg e2 (Expr.two.mul e3) t hy rfl)) hy))
                (fun hy => Or.inr (And.intro (law.mul_left_cancel (closed.two_ne_zero law.ring)
                  (proveOf₂ R vars (Expr.two.mul e1) (Expr.two.mul (e0.neg.mul e3).neg) .one
                    (tE e0 e1 e2) .zero e0.neg e2 (Expr.two.mul e3).neg t hy rfl)) hy)))))
            (fun t => False.elim (not_three_mul_square law closed (Nat.succ_ne_zero Nat.zero)
              (R.trans (squares e.left t)
                (prove f.ring R empty (value .one .one) (numeral 3) rfl)))))))))
    (fun h => list.mpr (h.elim Or.inl (Or.rec (fun e => Or.inr (Or.inl e))
      (fun e =>
        have found (hn : f.ring.eqv (norm f.ring z) f.ring.one)
            (ht : f.ring.eqv (trace f.ring z) f.ring.zero) :=
          Or.inr (Or.inr (Or.inr (And.intro hn (Or.inr (Or.inl ht)))))
        e.elim
          (fun g => found (R.trans (norm_congr R g) normJ) (R.trans (trace_congr R g) traceJ))
          (fun g => found (R.trans (norm_congr R g) (R.trans (norm_neg R j) normJ))
            (R.trans (trace_congr R g) (R.trans (trace_neg R j)
              (R.trans (R.neg_congr traceJ) R.neg_zero))))))))

/-- When `-3D` is a nonzero square `s²`, the elements of finite order are `1`, `-1` and the four
elements of trace `1` or `-1` whose coefficient of the generator is `3/s` or `-3/s`. -/
theorem isOfFinOrder_iff_of_sq_eq_neg_three_mul_discr {s : A}
    (hs : Not (f.ring.eqv s f.ring.zero))
    (hsq : f.ring.eqv (f.ring.square s) (f.ring.neg
      (f.ring.mul (f.ring.add f.ring.two f.ring.one) (discriminant f.ring b c))))
    (z : QuadPoly A b c) :
    Iff ((ring f.ring).IsOfFinOrder z)
      (Or (Equivalent f.ring z (one f.ring)) (Or (Equivalent f.ring z (neg f.ring (one f.ring)))
        (And (Or (f.ring.eqv (trace f.ring z) f.ring.one)
            (f.ring.eqv (trace f.ring z) (f.ring.neg f.ring.one)))
          (Or (f.ring.eqv z.linear
              (f.ring.mul (f.ring.add f.ring.two f.ring.one) (f.inv s)))
            (f.ring.eqv z.linear (f.ring.neg
              (f.ring.mul (f.ring.add f.ring.two f.ring.one) (f.inv s)))))))) :=
  let R := law.ring
  let D := discriminant f.ring b c
  let i := f.inv s
  let three' := f.ring.add f.ring.two f.ring.one
  let y := z.linear
  let list := isOfFinOrder_iff R closed (law.torsionFree closed) z
  let empty : Variables A := .nil f.ring
  let e₁ := Expr.neg Expr.one
  let four := Expr.two.square
  let value (t n : Expr) := threeE.neg.mul (t.square.sub (four.mul n))
  have hsq' : f.ring.eqv (f.ring.square s) (f.ring.mul (f.ring.neg three') D) :=
    R.trans hsq (R.symm (R.neg_mul three' D))
  have squares {n t : A} (hn : f.ring.eqv (norm f.ring z) n)
      (ht : f.ring.eqv (trace f.ring z) t) :=
    scaled_square law hsq' (discriminant_mul_square R z hn ht)
  have numeral_three : f.ring.eqv (f.ring.natCast 3) three' :=
    R.add_congr (R.add_congr (R.zero_add f.ring.one) (R.refl f.ring.one)) (R.refl f.ring.one)
  Iff.intro
    (fun h => (list.mp h).elim Or.inl (Or.rec (fun e => Or.inr (Or.inl e))
      (Or.rec
        (fun e => False.elim (not_square_neg law closed 11
          (R.trans (squares e.left e.right)
            (prove f.ring R empty (value .zero e₁) (numeral 12).neg rfl))))
        (fun e => e.right.elim
          (fun t => Or.inr (Or.inr (And.intro (Or.inr t)
            (quotient_of_square law closed 3 numeral_three hs
              (R.trans (squares e.left t)
                (prove f.ring R empty (value e₁ .one) threeE.square rfl))))))
          (Or.rec
            (fun t => False.elim (not_three_mul_square law closed (Nat.succ_ne_zero Nat.one)
              (R.trans (squares e.left t)
                (prove f.ring R empty (value .zero .one) (numeral 12) rfl))))
            (fun t => Or.inr (Or.inr (And.intro (Or.inl t)
              (quotient_of_square law closed 3 numeral_three hs
                (R.trans (squares e.left t)
                  (prove f.ring R empty (value .one .one) threeE.square rfl)))))))))))
    (fun h => list.mpr (h.elim Or.inl (Or.rec (fun e => Or.inr (Or.inl e))
      (fun e =>
        let q := f.ring.mul three' i
        have hy2 : f.ring.eqv (f.ring.square y) (f.ring.square q) :=
          e.right.elim (fun g => R.mul_congr g g) (fun g => R.trans (R.mul_congr g g)
            (prove f.ring R (.cons q (.nil f.ring)) (e0.neg.mul e0.neg) e0.square rfl))
        have hd : f.ring.eqv (f.ring.mul D (f.ring.square y)) (f.ring.neg three') :=
          law.mul_left_cancel (closed.three_ne_zero law.ring)
            (R.trans (R.mul_congr (R.refl three') (R.mul_congr (R.refl D) hy2))
              (proveOf₂ R (.cons s (.cons D (.cons i (.nil f.ring))))
                (threeE.mul (e1.mul (threeE.mul e2).square)) (threeE.mul threeE.neg)
                (threeE.square.mul e2.square) e0.square (threeE.mul e1).neg
                (threeE.square.mul ((e0.mul e2).add .one)).neg (e0.mul e2) .one hsq
                (law.mul_inv hs) rfl))
        have ht2 : f.ring.eqv (f.ring.square (trace f.ring z)) f.ring.one :=
          e.left.elim (fun g => R.trans (R.mul_congr g g) (R.mul_one f.ring.one))
            (fun g => R.trans (R.mul_congr g g) (prove f.ring R empty (e₁.mul e₁) .one rfl))
        have hn := norm_eq_one law closed ht2 hd
          (prove f.ring R empty (Expr.one.sub threeE.neg) four rfl)
        Or.inr (Or.inr (Or.inr (And.intro hn (e.left.elim (fun t => Or.inr (Or.inr t))
          Or.inl))))))))

end Omega.QuadPoly
