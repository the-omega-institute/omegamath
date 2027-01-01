/-
Copyright (c) 2027 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Octonion.CayleyDickson

/-!
Omega original. AXIOM-Ω §11, Proposition `prop:moufang` (i).

Artin's theorem here needs just four generators for the linear span. The
quadratic and reverse-product formulas give its multiplication table. The
only associator to check up to permutation is (a, ab, b). Polarization
propagates its vanishing without dividing by two.
-/

noncomputable section
@[expose] public section

namespace Omega.Octonion

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- The least linear subspace containing 1, a, b and ab, with equality
taken in the coefficient ring. The four vectors may be dependent. -/
def InSpan (a b x : Octonion A) : Prop :=
  ∀ P : Octonion A → Prop,
    (∀ {u v}, Equiv r u v → P u → P v) →
    (∀ {u v}, P u → P v → P (add r u v)) →
    (∀ s, ∀ {u}, P u → P (scale r s u)) →
    P (one r) → P a → P b → P (mul r a b) → P x

theorem inSpan_one (a b : Octonion A) : InSpan r a b (one r) :=
  fun _ _ _ _ e _ _ _ => e

theorem inSpan_left (a b : Octonion A) : InSpan r a b a :=
  fun _ _ _ _ _ x _ _ => x

theorem inSpan_right (a b : Octonion A) : InSpan r a b b :=
  fun _ _ _ _ _ _ y _ => y

theorem inSpan_product (a b : Octonion A) : InSpan r a b (mul r a b) :=
  fun _ _ _ _ _ _ _ d => d

variable {r} {a b x y z u v : Octonion A}

theorem span_congr (h : Equiv r x y) (hx : InSpan r a b x) : InSpan r a b y :=
  fun P eq plus smul e i j k => eq h (hx P eq plus smul e i j k)

theorem span_add (hx : InSpan r a b x) (hy : InSpan r a b y) : InSpan r a b (add r x y) :=
  fun P eq plus smul e i j k => plus (hx P eq plus smul e i j k) (hy P eq plus smul e i j k)

theorem span_scale (s : A) (hx : InSpan r a b x) : InSpan r a b (scale r s x) :=
  fun P eq plus smul e i j k => smul s (hx P eq plus smul e i j k)

variable (law : r.Laws)
include law

theorem span_sub (hx : InSpan r a b x) (hy : InSpan r a b y) : InSpan r a b (sub r x y) :=
  span_add hx (span_congr (symm law (neg_eq law y)) (span_scale _ hy))

theorem span_conj (hx : InSpan r a b x) : InSpan r a b (conj r x) :=
  span_congr (symm law (conj_eq law x)) (span_sub law (span_scale _ (inSpan_one r a b)) hx)

private theorem span_square (hx : InSpan r a b x) : InSpan r a b (mul r x x) :=
  span_congr (symm law (square_eq law x))
    (span_sub law (span_scale _ hx) (span_scale _ (inSpan_one r a b)))

private theorem reverse (hx : InSpan r a b x) (hy : InSpan r a b y)
    (h : InSpan r a b (mul r x y)) : InSpan r a b (mul r y x) :=
  span_congr (symm law (reverse_mul law x y)) (span_sub law
    (span_sub law (span_add (span_scale _ hx) (span_scale _ hy))
      (span_scale _ (inSpan_one r a b))) h)

/-- Write the square as a sum so that only linearity is needed below. -/
private theorem square_sum (x : Octonion A) :
    Equiv r (mul r x x) (add r (scale r (trace r x) x)
      (scale r (r.neg r.one) (scale r (normSq r x) (one r)))) :=
  trans law (square_eq law x) (add_congr law (refl law _) (neg_eq law _))

private theorem span_row (hx : InSpan r a b x)
    (ha : InSpan r a b (mul r x a)) (hb : InSpan r a b (mul r x b))
    (hd : InSpan r a b (mul r x (mul r a b))) (hy : InSpan r a b y) :
    InSpan r a b (mul r x y) :=
  hy (fun t => InSpan r a b (mul r x t))
    (fun h => span_congr (mul_congr law (refl law x) h))
    (fun p q => span_congr (symm law (mul_add law _ _ _)) (span_add p q))
    (fun s {t} p => span_congr (symm law (mul_scale law s x t)) (span_scale s p))
    (span_congr (symm law (mul_one law x)) hx) ha hb hd

/-- All sixteen products reduce to the span. For d = ab, use a d = a² b
and d b = a b², then recover the reversed products by polarization. -/
theorem span_mul (hx : InSpan r a b x) (hy : InSpan r a b y) : InSpan r a b (mul r x y) :=
  have i := inSpan_left r a b
  have j := inSpan_right r a b
  have d := inSpan_product r a b
  have left (s : A) {t : Octonion A} (h : InSpan r a b (mul r t b)) :
      InSpan r a b (mul r (scale r s t) b) :=
    span_congr (symm law (scale_mul law s t b)) (span_scale s h)
  have right (s : A) {t : Octonion A} (h : InSpan r a b (mul r a t)) :
      InSpan r a b (mul r a (scale r s t)) :=
    span_congr (symm law (mul_scale law s a t)) (span_scale s h)
  have ad := span_congr (left_alternative law a b)
    (span_congr (symm law (mul_congr law (square_sum law a) (refl law b)))
      (span_congr (symm law (add_mul law _ _ b))
        (span_add (left _ d) (left _ (left _ (span_congr (symm law (one_mul law b)) j))))))
  have db := span_congr (symm law (right_alternative law a b))
    (span_congr (symm law (mul_congr law (refl law a) (square_sum law b)))
      (span_congr (symm law (mul_add law a _ _))
        (span_add (right _ d) (right _ (right _ (span_congr (symm law (mul_one law a)) i))))))
  hx (fun t => InSpan r a b (mul r t y))
    (fun h => span_congr (mul_congr law h (refl law y)))
    (fun p q => span_congr (symm law (add_mul law _ _ _)) (span_add p q))
    (fun s {t} p => span_congr (symm law (scale_mul law s t y)) (span_scale s p))
    (span_congr (symm law (one_mul law y)) hy)
    (span_row law i (span_square law i) d ad hy)
    (span_row law j (reverse law i j d) (span_square law j) (reverse law d j db) hy)
    (span_row law d (reverse law i d ad) db (span_square law d) hy)

theorem span_heap (hx : InSpan r a b x) (hy : InSpan r a b y) (hz : InSpan r a b z) :
    InSpan r a b (heap r x y z) :=
  span_mul law (span_mul law hx (span_conj law hy)) hz

/-! ### Vanishing of the associator -/

private def Assoc (r : CommRingOps A rel) (x y z : Octonion A) : Prop :=
  Equiv r (mul r (mul r x y) z) (mul r x (mul r y z))

/-- In an expanded alternative law, cancel the two diagonal terms
and one known mixed term. No scalar cancellation is involved. -/
private theorem cancel_cross {p q s t p' q' s' t' : Octonion A}
    (hp : Equiv r p p') (hq : Equiv r q q') (ht : Equiv r t t')
    (h : Equiv r (add r (add r p q) (add r s t)) (add r (add r p' q') (add r s' t'))) :
    Equiv r s s' :=
  have tail := add_cancel_left law (trans law h
    (add_congr law (symm law (add_congr law hp hq)) (refl law _)))
  add_cancel_left law (trans law (add_comm law t s)
    (trans law tail (trans law (add_comm law s' t') (add_congr law (symm law ht) (refl law s')))))

private theorem swap_first (h : Assoc r x y z) : Assoc r y x z :=
  let w := add r x y
  have l (t : Octonion A) := trans law (mul_congr law (mul_add law t x y) (refl law z))
    (add_mul law _ _ z)
  have m (t : Octonion A) := trans law (mul_congr law (refl law t) (add_mul law x y z))
    (mul_add law t _ _)
  have lhs := trans law (mul_congr law (add_mul law x y w) (refl law z))
    (trans law (add_mul law _ _ z) (add_congr law (l x) (l y)))
  have rhs := trans law (add_mul law x y (mul r w z)) (add_congr law (m x) (m y))
  cancel_cross law (left_alternative law x z) h (left_alternative law y z)
    (trans law (symm law lhs) (trans law (left_alternative law w z) rhs))

private theorem swap_last (h : Assoc r x y z) : Assoc r x z y :=
  let w := add r y z
  have l (t : Octonion A) := mul_add law (mul r x t) y z
  have m (t : Octonion A) := trans law (mul_congr law (refl law x) (mul_add law t y z))
    (mul_add law x _ _)
  have lhs := trans law (mul_congr law (mul_add law x y z) (refl law w))
    (trans law (add_mul law _ _ w) (add_congr law (l y) (l z)))
  have rhs := trans law (mul_congr law (refl law x) (add_mul law y z w))
    (trans law (mul_add law x _ _) (add_congr law (m y) (m z)))
  cancel_cross law (right_alternative law x y) h (right_alternative law x z)
    (trans law (symm law lhs) (trans law (right_alternative law x w) rhs))

private theorem cycle (h : Assoc r x y z) : Assoc r y z x :=
  swap_last law (swap_first law h)

/-- For fixed first and second entries, the associator is linear in the third. -/
private theorem extend_last (ha : Assoc r x y a) (hb : Assoc r x y b)
    (hd : Assoc r x y (mul r a b)) (hz : InSpan r a b z) : Assoc r x y z :=
  hz (Assoc r x y)
    (fun e h => trans law (mul_congr law (refl law _) (symm law e))
      (trans law h (mul_congr law (refl law x) (mul_congr law (refl law y) e))))
    (fun {s t} p q => trans law (mul_add law _ s t)
      (trans law (add_congr law p q) (symm law (trans law
        (mul_congr law (refl law x) (mul_add law y s t)) (mul_add law x _ _)))))
    (fun k {s} p => trans law (mul_scale law k _ s)
      (trans law (scale_congr law (law.refl k) p) (symm law (trans law
        (mul_congr law (refl law x) (mul_scale law k y s)) (mul_scale law k x _)))))
    (trans law (mul_one law _) (symm law (mul_congr law (refl law x) (mul_one law y)))) ha hb hd

/-- Both parenthesizations of (a, ab, b) reduce to a² b². -/
private theorem generator_triple (a b : Octonion A) : Assoc r a (mul r a b) b :=
  trans law (mul_congr law (symm law (left_alternative law a b)) (refl law b))
    (trans law (right_alternative law (mul r a a) b)
      (trans law (left_alternative law a (mul r b b))
        (mul_congr law (refl law a) (symm law (right_alternative law a b)))))

/-- Artin's theorem for octonions over a commutative ring. -/
theorem span_assoc (hx : InSpan r a b x) (hy : InSpan r a b y) (hz : InSpan r a b z) :
    Equiv r (mul r (mul r x y) z) (mul r x (mul r y z)) :=
  let d := mul r a b
  have key := generator_triple law a b
  have ab := extend_last law (flexible law a b) (right_alternative law a b)
    (swap_last law key) hx
  have ad := extend_last law (flexible law a d) key (right_alternative law a d) hx
  have bd := extend_last law (cycle law (swap_last law key)) (flexible law b d)
    (right_alternative law b d) hx
  have ax := extend_last law (flexible law a x) (swap_last law ab) (swap_last law ad) hy
  have bx := extend_last law (cycle law ab) (flexible law b x) (swap_last law bd) hy
  have dx := extend_last law (cycle law ad) (cycle law bd) (flexible law d x) hy
  extend_last law (cycle law ax) (cycle law bx) (cycle law dx) hz

/-- The full five-place law holds in each two-generator subsystem. -/
theorem span_para_assoc (hx : InSpan r a b x) (hy : InSpan r a b y) (hz : InSpan r a b z)
    (hu : InSpan r a b u) (hv : InSpan r a b v) :
    Equiv r (heap r (heap r x y z) u v) (heap r x y (heap r z u v)) :=
  have p := span_mul law hx (span_conj law hy)
  have q := span_conj law hu
  trans law (mul_congr law (span_assoc law p hz q) (refl law v))
    (span_assoc law p (span_mul law hz q) hv)

end Omega.Octonion
