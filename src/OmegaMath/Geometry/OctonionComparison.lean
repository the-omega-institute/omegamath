/-
Copyright (c) 2027 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Octonion.TwoGenerated
public import OmegaMath.Geometry.OctonionClock
public import OmegaMath.Algebra.OrderedRing.Basic

/-!
Omega original. AXIOM-Ω §11, Proposition moufang (i).

The comparison is four times κ. Both transport identities and the return
along x have homogeneous forms over any commutative ring. Separating the
diagonal and the antipode requires that only zero have squared norm zero.
We prove this condition, and the bounds on the comparison, for ordered rings.
-/

noncomputable section
@[expose] public section

namespace Omega.Octonion
open Polynomial

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- The numerator of κ with denominator four. -/
def comparison (x y : Octonion A) : A := normSq r (add r x y)

/-- Anisotropy of the eight-square form, stated up to the coefficient relation. -/
def Definite : Prop := ∀ x : Octonion A, r.eqv (normSq r x) r.zero → Equiv r x (zero r)

variable {r} (law : r.Laws)
include law

/-! ### Transport -/

theorem normSq_heap (x y z : Octonion A) :
    r.eqv (normSq r (heap r x y z)) (r.mul (r.mul (normSq r x) (normSq r y)) (normSq r z)) :=
  law.trans (normSq_mul law _ z) (law.mul_congr
    (law.trans (normSq_mul law x _) (law.mul_congr (law.refl _) (normSq_conj law y)))
    (law.refl _))

private theorem mul_unit {s t : A} (hs : r.eqv s r.one) (ht : r.eqv t r.one) :
    r.eqv (r.mul s t) r.one :=
  law.trans (law.mul_congr hs ht) (law.mul_one _)

theorem heap_unit (x y z : Octonion A) (hx : IsUnit r x) (hy : IsUnit r y) (hz : IsUnit r z) :
    IsUnit r (heap r x y z) :=
  law.trans (normSq_heap law x y z) (mul_unit law (mul_unit law hx hy) hz)

private theorem scale_one_mul (s : A) (z : Octonion A) :
    Equiv r (mul r (scale r s (one r)) z) (scale r s z) :=
  trans law (scale_mul law s (one r) z) (scale_congr law (law.refl s) (one_mul law z))

private theorem scale_unit {s : A} (hs : r.eqv s r.one) (x : Octonion A) :
    Equiv r (scale r s x) x :=
  trans law (scale_congr law hs (refl law x)) (one_scale law x)

theorem heap_left_scaled (x z : Octonion A) :
    Equiv r (heap r x x z) (scale r (normSq r x) z) :=
  trans law (mul_congr law (mul_conj_self law x) (refl law z)) (scale_one_mul law _ z)

theorem heap_left (x z : Octonion A) (hx : IsUnit r x) : Equiv r (heap r x x z) z :=
  trans law (heap_left_scaled law x z) (scale_unit law hx z)

theorem heap_right (x z : Octonion A) (hz : IsUnit r z) : Equiv r (heap r x z z) x :=
  trans law (mul_conj_mul law x z) (scale_unit law hz x)

/-! ### Comparison and its two transport symmetries -/

private def U := variables Nat.zero
private def V := variables Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ

theorem normSq_add (x y : Octonion A) :
    r.eqv (normSq r (add r x y))
      (r.add (r.add (normSq r x) (normSq r y)) (r.mul r.two (dot r x y))) :=
  let e := exprRing
  prove r law (values x (values y (.nil r))) (normSq e (add e U V))
    (((normSq e U).add (normSq e V)).add (Expr.two.mul (dot e U V))) rfl

theorem comparison_unit (x y : Octonion A) (hx : IsUnit r x) (hy : IsUnit r y) :
    r.eqv (comparison r x y) (r.add r.two (r.mul r.two (dot r x y))) :=
  law.trans (normSq_add law x y) (law.add_congr (law.add_congr hx hy) (law.refl _))

theorem comparison_symm (x y : Octonion A) : r.eqv (comparison r x y) (comparison r y x) :=
  normSq_congr law (add_comm law x y)

theorem comparison_right_scaled (x y u v : Octonion A) :
    r.eqv (comparison r (heap r x u v) (heap r y u v))
      (r.mul (r.mul (normSq r u) (normSq r v)) (comparison r x y)) :=
  have h := trans law (mul_congr law (add_mul law x y (conj r u)) (refl law v))
    (add_mul law _ _ v)
  law.trans (law.symm (normSq_congr law h)) (law.trans (normSq_heap law (add r x y) u v)
    (law.trans (law.mul_assoc _ _ _) (law.mul_comm _ _)))

theorem comparison_left_scaled (x y u v : Octonion A) :
    r.eqv (comparison r (heap r u v x) (heap r u v y))
      (r.mul (r.mul (normSq r u) (normSq r v)) (comparison r x y)) :=
  law.trans (law.symm (normSq_congr law (mul_add law (mul r u (conj r v)) x y)))
    (normSq_heap law u v (add r x y))

theorem comparison_right (x y u v : Octonion A) (hu : IsUnit r u) (hv : IsUnit r v) :
    r.eqv (comparison r (heap r x u v) (heap r y u v)) (comparison r x y) :=
  law.trans (comparison_right_scaled law x y u v)
    (law.trans (law.mul_congr (mul_unit law hu hv) (law.refl _)) (law.one_mul _))

theorem comparison_left (x y u v : Octonion A) (hu : IsUnit r u) (hv : IsUnit r v) :
    r.eqv (comparison r (heap r u v x) (heap r u v y)) (comparison r x y) :=
  law.trans (comparison_left_scaled law x y u v)
    (law.trans (law.mul_congr (mul_unit law hu hv) (law.refl _)) (law.one_mul _))

/-! ### Faithfulness and antipodes -/

theorem parallelogram (x y : Octonion A) :
    r.eqv (r.add (comparison r x y) (normSq r (sub r x y)))
      (r.mul r.two (r.add (normSq r x) (normSq r y))) :=
  let e := exprRing
  prove r law (values x (values y (.nil r)))
    ((comparison e U V).add (normSq e (sub e U V)))
    (Expr.two.mul ((normSq e U).add (normSq e V))) rfl

theorem parallelogram_unit (x y : Octonion A) (hx : IsUnit r x) (hy : IsUnit r y) :
    r.eqv (r.add (comparison r x y) (normSq r (sub r x y))) (r.square r.two) :=
  law.trans (parallelogram law x y) (law.mul_congr (law.refl _) (law.add_congr hx hy))

/-- No cancellation of two or positivity is needed for the distance test. -/
theorem comparison_four_iff (x y : Octonion A) (hx : IsUnit r x) (hy : IsUnit r y) :
    Iff (r.eqv (comparison r x y) (r.square r.two)) (r.eqv (normSq r (sub r x y)) r.zero) :=
  have p := parallelogram_unit law x y hx hy
  Iff.intro
    (fun h => law.add_left_cancel (law.trans p (law.symm (law.trans (law.add_zero _) h))))
    (fun h => law.trans (law.symm (law.trans (law.add_congr (law.refl _) h) (law.add_zero _))) p)

theorem antipode_unit (x : Octonion A) (hx : IsUnit r x) : IsUnit r (neg r x) :=
  law.trans (prove r law (values x (.nil r)) (normSq exprRing (neg exprRing U))
    (normSq exprRing U) rfl) hx

theorem comparison_antipode (x : Octonion A) : r.eqv (comparison r x (neg r x)) r.zero :=
  law.trans (normSq_congr law (add_neg law x))
    (prove r law (.nil r) (normSq exprRing (zero exprRing)) .zero rfl)

theorem comparison_zero_iff (hd : Definite r) (x y : Octonion A) :
    Iff (r.eqv (comparison r x y) r.zero) (Equiv r y (neg r x)) :=
  Iff.intro
    (fun h => add_cancel_left law (trans law (hd _ h) (symm law (add_neg law x))))
    (fun h => law.trans (normSq_congr law (add_congr law (refl law x) h))
      (comparison_antipode law x))

theorem comparison_faithful (hd : Definite r) (x y : Octonion A) (hx : IsUnit r x)
    (hy : IsUnit r y) :
    Iff (r.eqv (comparison r x y) (r.square r.two)) (Equiv r x y) :=
  have h := comparison_four_iff law x y hx hy
  have k := comparison_zero_iff law hd x (neg r y)
  Iff.intro (fun p => trans law (symm law (neg_neg law x))
    (trans law (neg_congr law (symm law (k.mp (h.mp p)))) (neg_neg law y)))
    (fun p => h.mpr (k.mpr (neg_congr law (symm law p))))

/-! ### The return along x -/

/-- Right multiplication by x turns the trace identity into the reflection
formula. The second summand reduces by conjugate cancellation. -/
theorem reflection_sum (x w : Octonion A) :
    Equiv r (add r (scale r (normSq r x) w) (heap r x w x))
      (scale r (r.mul r.two (dot r x w)) x) :=
  have h := trans law (mul_congr law (trace_pair law x w) (refl law x)) (scale_one_mul law _ x)
  trans law (add_comm law _ _)
    (trans law (add_congr law (refl law _) (symm law (mul_conj_mul law w x)))
      (trans law (symm law (add_mul law _ _ x)) h))

/-! ### Moufang identities -/

private theorem regroup (a b c d : Octonion A) :
    Equiv r (add r (add r a b) (add r c d)) (add r (add r a c) (add r b d)) :=
  trans law (add_assoc law a b _)
    (trans law (add_congr law (refl law a) (trans law (symm law (add_assoc law b c d))
      (trans law (add_congr law (add_comm law b c) (refl law d)) (add_assoc law c b d))))
      (symm law (add_assoc law a c _)))

private theorem scale_sum (s t : A) (x : Octonion A) :
    Equiv r (scale r (r.add s t) x) (add r (scale r s x) (scale r t x)) :=
  ⟨⟨law.add_mul _ _ _, law.add_mul _ _ _, law.add_mul _ _ _, law.add_mul _ _ _⟩,
   ⟨law.add_mul _ _ _, law.add_mul _ _ _, law.add_mul _ _ _, law.add_mul _ _ _⟩⟩

/-- Polarize L(x)L(x̄) = N(x)I. Only the diagonal terms are cancelled. -/
theorem polar_inverse (x y t : Octonion A) :
    Equiv r (add r (mul r y (mul r (conj r x) t)) (mul r x (mul r (conj r y) t)))
      (scale r (r.mul r.two (dot r x y)) t) :=
  let w := add r x y
  have h := trans law (mul_congr law (conj_add law x y) (refl law t)) (add_mul law _ _ t)
  have row (p : Octonion A) := trans law (mul_congr law (refl law p) h) (mul_add law p _ _)
  have lhs := trans law (add_mul law x y (mul r (conj r w) t))
    (trans law (add_congr law (row x) (trans law (row y) (add_comm law _ _)))
      (trans law (regroup law _ _ _ _) (add_congr law
        (add_congr law (mul_conj_left law x t) (mul_conj_left law y t)) (add_comm law _ _))))
  have rhs := trans law (scale_congr law (normSq_add law x y) (refl law t))
    (trans law (scale_sum law _ _ t) (add_congr law (scale_sum law _ _ t) (refl law _)))
  add_cancel_left law (trans law (symm law lhs) (trans law (mul_conj_left law w t) rhs))

private theorem cross_term (p q t : Octonion A) :
    Equiv r (add r (mul r (conj r q) (mul r (conj r p) t)) (mul r p (mul r q t)))
      (scale r (r.mul r.two (dot r p (conj r q))) t) :=
  trans law (add_congr law (refl law _) (mul_congr law (refl law p)
    (mul_congr law (symm law (conj_conj law q)) (refl law t)))) (polar_inverse law p (conj r q) t)

private theorem sandwich (z x : Octonion A) :
    Equiv r (add r (scale r (normSq r z) (conj r x)) (mul r (mul r z x) z))
      (scale r (r.mul r.two (dot r z (conj r x))) z) :=
  trans law (add_congr law (refl law _) (mul_congr law
    (mul_congr law (refl law z) (symm law (conj_conj law x))) (refl law z)))
    (reflection_sum law z (conj r x))

theorem moufang_left (z x y : Octonion A) :
    Equiv r (mul r z (mul r x (mul r z y))) (mul r (mul r (mul r z x) z) y) :=
  have h := trans law (mul_congr law (refl law (conj r x)) (conj_mul_left law z y))
    (trans law (mul_scale law _ _ y) (symm law (scale_mul law _ _ y)))
  have lhs := trans law (add_congr law (symm law h) (refl law _)) (cross_term law z x (mul r z y))
  have rhs := trans law (symm law (add_mul law _ _ y))
    (trans law (mul_congr law (sandwich law z x) (refl law y)) (scale_mul law _ z y))
  add_cancel_left law (trans law lhs (symm law rhs))

theorem moufang_middle_flex (z x y : Octonion A) :
    Equiv r (mul r (mul r z x) (mul r y z)) (mul r (mul r z (mul r x y)) z) :=
  have k := trans law (mul_congr law (conj_mul law z x) (refl law z))
    (mul_conj_mul law (conj r x) z)
  have h := trans law (mul_congr law (refl law (conj r y)) k)
    (trans law (mul_scale law _ _ _) (scale_congr law (law.refl _) (symm law (conj_mul law x y))))
  have d := law.trans (dot_mul_right law z x (conj r y))
    (dot_congr law (refl law z) (symm law (conj_mul law x y)))
  add_cancel_left law (trans law (add_congr law (symm law h) (refl law _))
    (trans law (cross_term law (mul r z x) y z)
      (trans law (scale_congr law (law.mul_congr (law.refl _) d) (refl law z))
        (symm law (sandwich law z (mul r x y))))))

theorem moufang_middle (z x y : Octonion A) :
    Equiv r (mul r (mul r z x) (mul r y z)) (mul r z (mul r (mul r x y) z)) :=
  trans law (moufang_middle_flex law z x y) (flexible law z (mul r x y))

/-- Conjugation reverses the left identity. -/
theorem moufang_right (x z y : Octonion A) :
    Equiv r (mul r x (mul r z (mul r y z))) (mul r (mul r (mul r x z) y) z) :=
  have turn {a b c d : Octonion A} (p : Equiv r (conj r a) c) (q : Equiv r (conj r b) d) :=
    trans law (conj_mul law a b) (mul_congr law q p)
  have cx := refl law (conj r x)
  have cy := refl law (conj r y)
  have cz := refl law (conj r z)
  have h := trans law (turn (turn (turn cx cz) cy) cz)
    (trans law (moufang_left law (conj r z) (conj r y) (conj r x))
      (symm law (turn cx (turn cz (turn cy cz)))))
  trans law (symm law (conj_conj law _))
    (trans law (conj_congr law (symm law h)) (conj_conj law _))

/-! ### Round trip -/

theorem reflection (x w : Octonion A) :
    Equiv r (heap r x w x)
      (sub r (scale r (r.mul r.two (dot r x w)) x) (scale r (normSq r x) w)) :=
  let a := scale r (r.mul r.two (dot r x w)) x
  let b := scale r (normSq r x) w
  add_cancel_left law (trans law (reflection_sum law x w)
    (symm law (trans law (add_comm law b (sub r a b)) (sub_add_cancel law a b))))

theorem reflection_unit (x w : Octonion A) (hx : IsUnit r x) :
    Equiv r (heap r x w x) (sub r (scale r (r.mul r.two (dot r x w)) x) w) :=
  trans law (reflection law x w) (add_congr law (refl law _) (neg_congr law (scale_unit law hx w)))

/-- The homogeneous return pairs the transport with the equally scaled input. -/
theorem round_trip_scaled (x w : Octonion A) :
    r.eqv (comparison r (scale r (normSq r x) w) (heap r x w x))
      (r.mul (r.square (r.mul r.two (dot r w x))) (normSq r x)) :=
  have h := trans law (reflection_sum law x w)
    (scale_congr law (law.mul_congr (law.refl _) (dot_comm law x w)) (refl law x))
  law.trans (normSq_congr law h) (normSq_scale law _ x)

private theorem dot_reflection (x w : Octonion A) :
    r.eqv (dot r w (heap r x w x))
      (r.sub (r.mul (r.mul r.two (dot r w x)) (dot r w x)) (r.mul (normSq r x) (normSq r w))) :=
  let s := r.mul r.two (dot r w x)
  let t := normSq r x
  have h := trans law (reflection law x w) (add_congr law
    (scale_congr law (law.mul_congr (law.refl _) (dot_comm law x w)) (refl law x))
    (refl law _))
  have k := law.add_congr (RingQuaternion.dot_combine law s t x.lo w.lo w.lo)
    (RingQuaternion.dot_combine law s t x.hi w.hi w.hi)
  let vars := Variables.cons s (.cons t (.cons (RingQuaternion.dot r w.lo x.lo)
    (.cons (RingQuaternion.normSq r w.lo) (.cons (RingQuaternion.dot r w.hi x.hi)
    (.cons (RingQuaternion.normSq r w.hi) (.nil r))))))
  law.trans (dot_congr law (refl law w) h) (law.trans k (prove r law vars
    (((e0.mul e2).sub (e1.mul e3)).add ((e0.mul e4).sub (e1.mul e5)))
    ((e0.mul (e2.add e4)).sub (e1.mul (e3.add e5))) rfl))

/-- Keeping w unscaled adds exactly the squared length defect of x times N(w). -/
theorem round_trip_defect (x w : Octonion A) :
    r.eqv (comparison r w (heap r x w x))
      (r.add (r.square (r.mul r.two (dot r w x)))
        (r.mul (r.square (r.sub r.one (normSq r x))) (normSq r w))) :=
  have h := law.add_congr (law.add_congr (law.refl (normSq r w)) (normSq_heap law x w x))
    (law.mul_congr (law.refl r.two) (dot_reflection law x w))
  law.trans (normSq_add law w (heap r x w x)) (law.trans h
    (prove r law (.cons (normSq r w) (.cons (normSq r x) (.cons (dot r w x) (.nil r))))
      ((e0.add ((e1.mul e0).mul e1)).add
        (Expr.two.mul (((Expr.two.mul e2).mul e2).sub (e1.mul e0))))
      ((Expr.two.mul e2).square.add ((Expr.one.sub e1).square.mul e0)) rfl))

/-- The input w may have arbitrary length. -/
theorem round_trip (x w : Octonion A) (hx : IsUnit r x) :
    r.eqv (comparison r w (heap r x w x)) (r.square (r.mul r.two (dot r w x))) :=
  law.trans (normSq_congr law (add_congr law (symm law (scale_unit law hx w)) (refl law _)))
    (law.trans (round_trip_scaled law x w)
      (law.trans (law.mul_congr (law.refl _) hx) (law.mul_one _)))

/-- Written solely in comparisons, 4κ(w,[x,w,x]) = (4κ(w,x) − 2)². -/
theorem round_trip_comparison (x w : Octonion A) (hx : IsUnit r x) (hw : IsUnit r w) :
    r.eqv (comparison r w (heap r x w x)) (r.square (r.sub (comparison r w x) r.two)) :=
  have h := law.trans (law.sub_congr (comparison_unit law w x hw hx) (law.refl r.two))
    (prove r law (.cons (r.mul r.two (dot r w x)) (.nil r)) ((Expr.two.add e0).sub Expr.two) e0 rfl)
  law.trans (round_trip law x w hx) (law.symm (law.mul_congr h h))

omit law

/-! ### Ordered rings -/

variable {o : OrderedRingOps A rel} (ord : o.Laws)
include ord

private theorem quat_nonneg (a : RingQuaternion A) :
    o.le o.ring.zero (RingQuaternion.normSq o.ring a) :=
  ord.add_nonneg (ord.add_nonneg (ord.square_nonneg a.w) (ord.square_nonneg a.x))
    (ord.add_nonneg (ord.square_nonneg a.y) (ord.square_nonneg a.z))

theorem normSq_nonneg (x : Octonion A) : o.le o.ring.zero (normSq o.ring x) :=
  ord.add_nonneg (quat_nonneg ord x.lo) (quat_nonneg ord x.hi)

/-- On the unit sphere the cleared comparison takes values between zero and four. -/
theorem comparison_bounds (x y : Octonion A) (hx : IsUnit o.ring x) (hy : IsUnit o.ring y) :
    And (o.le o.ring.zero (comparison o.ring x y))
      (o.le (comparison o.ring x y) (o.ring.square o.ring.two)) :=
  And.intro (normSq_nonneg ord (add o.ring x y))
    (ord.le_congr (ord.ring.add_zero _) (parallelogram_unit ord.ring x y hx hy)
      (ord.add_le_add_left (normSq_nonneg ord (sub o.ring x y)) _))

private theorem parts_zero {a b : A} (ha : o.le o.ring.zero a) (hb : o.le o.ring.zero b)
    (h : o.ring.eqv (o.ring.add a b) o.ring.zero) :
    And (o.ring.eqv a o.ring.zero) (o.ring.eqv b o.ring.zero) :=
  ⟨ord.le_antisymm (ord.le_congr (ord.ring.add_zero a) h (ord.add_le_add_left hb a)) ha,
    ord.le_antisymm (ord.le_congr (ord.ring.zero_add b) h (ord.add_le_add_right ha b)) hb⟩

private theorem square_zero (a : A) (h : o.ring.eqv (o.ring.square a) o.ring.zero) :
    o.ring.eqv a o.ring.zero :=
  let R := ord.ring
  have nonpos : ∀ t, o.ring.eqv (o.ring.square t) o.ring.zero → o.le t o.ring.zero :=
    fun t e => (ord.lt_or_le o.ring.zero t).elim
      (fun g => False.elim (ord.mul_pos g g (ord.le_of_eqv e))) (fun g => g)
  have n := nonpos (o.ring.neg a) (R.trans
    (prove o.ring R (.cons a (.nil o.ring)) e0.neg.square e0.square rfl) h)
  ord.le_antisymm (nonpos a h) (ord.le_congr (R.refl _) (R.neg_neg a) (ord.neg_nonneg n))

private theorem pair_zero (a b : A)
    (h : o.ring.eqv (o.ring.add (o.ring.square a) (o.ring.square b)) o.ring.zero) :
    And (o.ring.eqv a o.ring.zero) (o.ring.eqv b o.ring.zero) :=
  have z := parts_zero ord (ord.square_nonneg a) (ord.square_nonneg b) h
  ⟨square_zero ord a z.left, square_zero ord b z.right⟩

private theorem quat_zero (a : RingQuaternion A)
    (h : o.ring.eqv (RingQuaternion.normSq o.ring a) o.ring.zero) :
    RingQuaternion.Equiv o.ring a (RingQuaternion.scalar o.ring o.ring.zero) :=
  have z := parts_zero ord (ord.add_nonneg (ord.square_nonneg a.w) (ord.square_nonneg a.x))
    (ord.add_nonneg (ord.square_nonneg a.y) (ord.square_nonneg a.z)) h
  have p := pair_zero ord a.w a.x z.left
  ⟨p.left, p.right, pair_zero ord a.y a.z z.right⟩

/-- An ordered ring supplies the hypothesis for faithfulness and antipode uniqueness. -/
theorem definite_of_order : Definite o.ring :=
  fun x h =>
    have z := parts_zero ord (quat_nonneg ord x.lo) (quat_nonneg ord x.hi) h
    ⟨quat_zero ord x.lo z.left, quat_zero ord x.hi z.right⟩

end Omega.Octonion
