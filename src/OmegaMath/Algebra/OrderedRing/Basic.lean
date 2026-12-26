/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.QuadraticExt.Ring

/-!
Omega original.

Linearly ordered commutative rings whose laws hold up to an equivalence relation. The order is
total and decided by a Boolean test, sums preserve it, and products of positive elements are
positive.

The carrier lies in `Type`, as for the ring operations it extends, not in an arbitrary universe.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- The operations of a commutative ring together with an order and a Boolean test for it. -/
structure OrderedRingOps (A : Type) (relation : A → A → Prop) where
  ring : CommRingOps A relation
  le : A → A → Prop
  leTest : A → A → Bool

namespace OrderedRingOps

variable {A : Type} {relation : A → A → Prop} (o : OrderedRingOps A relation)

/-- The strict order: the reverse bound fails. -/
def lt (a b : A) : Prop := Not (o.le b a)

/-- The lesser of two elements, returned as one of the two; a tie returns the first. -/
def min (a b : A) : A := Bool.rec (motive := fun _ => A) b a (o.leTest a b)

/-- The greater of two elements, returned as one of the two; a tie returns the second. -/
def max (a b : A) : A := Bool.rec (motive := fun _ => A) a b (o.leTest a b)

/-- The absolute value: the greater of an element and its negative. -/
def abs (a : A) : A := o.max a (o.ring.neg a)

/-- The laws of a linearly ordered commutative ring: the ring laws, a correct test, an order that
is reflexive and antisymmetric up to the relation, transitive and total, sums that preserve
bounds, positive products of positive elements, and zero strictly below one. -/
def Laws : Prop :=
  And o.ring.Laws
    (And (∀ a b, Iff (Eq (o.leTest a b) Bool.true) (o.le a b))
      (And (And (∀ a b, o.ring.eqv a b → o.le a b)
          (And (∀ a b c, o.le a b → o.le b c → o.le a c)
            (And (∀ a b, o.le a b → o.le b a → o.ring.eqv a b) (∀ a b, Or (o.le a b) (o.le b a)))))
        (And (∀ a b c, o.le a b → o.le (o.ring.add c a) (o.ring.add c b))
          (And (∀ a b, o.lt o.ring.zero a → o.lt o.ring.zero b → o.lt o.ring.zero (o.ring.mul a b))
            (o.lt o.ring.zero o.ring.one)))))

namespace Laws

variable {o} (law : o.Laws)
include law

/-- The commutative ring laws of an ordered commutative ring. -/
theorem ring : o.ring.Laws := law.left

/-- The Boolean test decides the order. -/
theorem leTest_iff (a b : A) : Iff (Eq (o.leTest a b) Bool.true) (o.le a b) := law.right.left a b

/-- Related elements are at most each other. -/
theorem le_of_eqv {a b : A} (h : o.ring.eqv a b) : o.le a b := law.right.right.left.left a b h

/-- The order is transitive. -/
theorem le_trans {a b c : A} (h : o.le a b) (g : o.le b c) : o.le a c :=
  law.right.right.left.right.left a b c h g

/-- Two elements that bound each other are related. -/
theorem le_antisymm {a b : A} (h : o.le a b) (g : o.le b a) : o.ring.eqv a b :=
  law.right.right.left.right.right.left a b h g

/-- Any two elements are comparable. -/
theorem le_total (a b : A) : Or (o.le a b) (o.le b a) :=
  law.right.right.left.right.right.right a b

/-- A common left summand may be added to a bound. -/
theorem add_le_add_left {a b : A} (h : o.le a b) (c : A) :
    o.le (o.ring.add c a) (o.ring.add c b) :=
  law.right.right.right.left a b c h

/-- The product of positive elements is positive. -/
theorem mul_pos {a b : A} (ha : o.lt o.ring.zero a) (hb : o.lt o.ring.zero b) :
    o.lt o.ring.zero (o.ring.mul a b) :=
  law.right.right.right.right.left a b ha hb

/-- Zero is strictly below one. -/
theorem zero_lt_one : o.lt o.ring.zero o.ring.one := law.right.right.right.right.right

/-! ### The order -/

/-- Every element is at most itself. -/
theorem le_refl (a : A) : o.le a a := law.le_of_eqv (law.ring.refl a)

/-- The order respects the relation in both arguments. -/
theorem le_congr {a a' b b' : A} (ha : o.ring.eqv a a') (hb : o.ring.eqv b b') (h : o.le a b) :
    o.le a' b' :=
  law.le_trans (law.le_of_eqv (law.ring.symm ha)) (law.le_trans h (law.le_of_eqv hb))

/-- The order is decidable. -/
theorem le_or_not_le (a b : A) : Or (o.le a b) (Not (o.le a b)) :=
  Bool.rec (motive := fun t => Eq (o.leTest a b) t → Or (o.le a b) (Not (o.le a b)))
    (fun e => Or.inr (fun h => Bool.noConfusion (e.symm.trans ((law.leTest_iff a b).mpr h))))
    (fun e => Or.inl ((law.leTest_iff a b).mp e)) (o.leTest a b) rfl

/-- If one element is not at most another, the second is at most the first. -/
theorem le_of_not_le {a b : A} (h : Not (o.le a b)) : o.le b a :=
  (law.le_total a b).elim (fun g => False.elim (h g)) (fun g => g)

/-- A strict bound is a bound. -/
theorem le_of_lt {a b : A} (h : o.lt a b) : o.le a b := law.le_of_not_le h

/-- Of two elements, either the first is strictly below the second or the second is at most the
first. -/
theorem lt_or_le (a b : A) : Or (o.lt a b) (o.le b a) := (law.le_or_not_le b a).elim Or.inr Or.inl

/-- The strict order respects the relation in both arguments. -/
theorem lt_congr {a a' b b' : A} (ha : o.ring.eqv a a') (hb : o.ring.eqv b b') (h : o.lt a b) :
    o.lt a' b' :=
  fun g => h (law.le_congr (law.ring.symm hb) (law.ring.symm ha) g)

/-- A strict bound followed by a bound is strict. -/
theorem lt_of_lt_of_le {a b c : A} (h : o.lt a b) (g : o.le b c) : o.lt a c :=
  fun k => h (law.le_trans g k)

/-- A bound followed by a strict bound is strict. -/
theorem lt_of_le_of_lt {a b c : A} (h : o.le a b) (g : o.lt b c) : o.lt a c :=
  fun k => g (law.le_trans k h)

/-- The relation of the ring is decidable. -/
theorem eqv_or_not (a b : A) : Or (o.ring.eqv a b) (Not (o.ring.eqv a b)) :=
  (law.le_or_not_le a b).elim
    (fun h => (law.le_or_not_le b a).elim (fun g => Or.inl (law.le_antisymm h g))
      (fun g => Or.inr (fun e => g (law.le_of_eqv (law.ring.symm e)))))
    (fun h => Or.inr (fun e => h (law.le_of_eqv e)))

/-- Zero is at most one. -/
theorem zero_le_one : o.le o.ring.zero o.ring.one := law.le_of_lt law.zero_lt_one

/-! ### Sums and differences -/

/-- A common right summand may be added to a bound. -/
theorem add_le_add_right {a b : A} (h : o.le a b) (c : A) :
    o.le (o.ring.add a c) (o.ring.add b c) :=
  law.le_congr (law.ring.add_comm c a) (law.ring.add_comm c b) (law.add_le_add_left h c)

/-- A common left summand may be cancelled from a bound. -/
theorem le_of_add_le_add_left {a b c : A} (h : o.le (o.ring.add c a) (o.ring.add c b)) :
    o.le a b :=
  let R := law.ring
  have cancel : ∀ x, o.ring.eqv (o.ring.add (o.ring.neg c) (o.ring.add c x)) x := fun x =>
    R.trans (R.symm (R.add_assoc (o.ring.neg c) c x)) (R.trans
      (R.add_congr (R.trans (R.add_comm (o.ring.neg c) c) (R.add_neg c)) (R.refl x)) (R.zero_add x))
  law.le_congr (cancel a) (cancel b) (law.add_le_add_left h (o.ring.neg c))

/-- Bounds may be added. -/
theorem add_le_add {a b c d : A} (h : o.le a b) (g : o.le c d) :
    o.le (o.ring.add a c) (o.ring.add b d) :=
  law.le_trans (law.add_le_add_right h c) (law.add_le_add_left g b)

/-- The sum of nonnegative elements is nonnegative. -/
theorem add_nonneg {a b : A} (ha : o.le o.ring.zero a) (hb : o.le o.ring.zero b) :
    o.le o.ring.zero (o.ring.add a b) :=
  law.le_congr (law.ring.add_zero o.ring.zero) (law.ring.refl _) (law.add_le_add ha hb)

/-- A difference is nonnegative exactly when the subtrahend is at most the minuend. -/
theorem sub_nonneg_iff {a b : A} : Iff (o.le o.ring.zero (o.ring.sub b a)) (o.le a b) :=
  let R := law.ring
  Iff.intro
    (fun h => law.le_congr (R.add_zero a)
      (R.trans (R.add_comm a (o.ring.sub b a)) (R.trans (R.add_assoc b (o.ring.neg a) a)
        (R.trans (R.add_congr (R.refl b) (R.trans (R.add_comm (o.ring.neg a) a) (R.add_neg a)))
          (R.add_zero b))))
      (law.add_le_add_left h a))
    (fun h => law.le_congr (R.add_neg a) (R.refl _) (law.add_le_add_right h (o.ring.neg a)))

/-- Negation reverses bounds. -/
theorem neg_le_neg {a b : A} (h : o.le a b) : o.le (o.ring.neg b) (o.ring.neg a) :=
  let R := law.ring
  law.sub_nonneg_iff.mp (law.le_congr (R.refl _)
    (R.trans (R.add_comm b (o.ring.neg a)) (R.add_congr (R.refl _) (R.symm (R.neg_neg b))))
    (law.sub_nonneg_iff.mpr h))

/-- The negative of a nonpositive element is nonnegative. -/
theorem neg_nonneg {a : A} (h : o.le a o.ring.zero) : o.le o.ring.zero (o.ring.neg a) :=
  law.le_congr law.ring.neg_zero (law.ring.refl _) (law.neg_le_neg h)

/-! ### Products -/

/-- The product of nonnegative elements is nonnegative. -/
theorem mul_nonneg {a b : A} (ha : o.le o.ring.zero a) (hb : o.le o.ring.zero b) :
    o.le o.ring.zero (o.ring.mul a b) :=
  let R := law.ring
  (law.le_or_not_le a o.ring.zero).elim
    (fun g => law.le_of_eqv (R.symm (R.trans (R.mul_congr (law.le_antisymm g ha) (R.refl b))
      (R.zero_mul b))))
    (fun ga => (law.le_or_not_le b o.ring.zero).elim
      (fun g => law.le_of_eqv (R.symm (R.trans (R.mul_congr (R.refl a) (law.le_antisymm g hb))
        (R.mul_zero a))))
      (fun gb => law.le_of_lt (law.mul_pos ga gb)))

/-- Squares are nonnegative. -/
theorem square_nonneg (a : A) : o.le o.ring.zero (o.ring.square a) :=
  let R := law.ring
  (law.le_total o.ring.zero a).elim (fun h => law.mul_nonneg h h)
    (fun h => law.le_congr (R.refl _)
      (R.trans (R.neg_mul a (o.ring.neg a))
        (R.trans (R.neg_congr (R.mul_neg a a)) (R.neg_neg (o.ring.mul a a))))
      (law.mul_nonneg (law.neg_nonneg h) (law.neg_nonneg h)))

/-- Multiplying on the left by a nonnegative element preserves bounds. -/
theorem mul_le_mul_of_nonneg_left {a b c : A} (hc : o.le o.ring.zero c) (h : o.le a b) :
    o.le (o.ring.mul c a) (o.ring.mul c b) :=
  let R := law.ring
  law.sub_nonneg_iff.mp (law.le_congr (R.refl _)
    (R.trans (R.mul_add c b (o.ring.neg a)) (R.add_congr (R.refl _) (R.mul_neg c a)))
    (law.mul_nonneg hc (law.sub_nonneg_iff.mpr h)))

/-- A positive left factor may be cancelled from a nonnegative product. -/
theorem nonneg_of_mul_nonneg {a b : A} (ha : o.lt o.ring.zero a)
    (h : o.le o.ring.zero (o.ring.mul a b)) : o.le o.ring.zero b :=
  let R := law.ring
  (law.le_or_not_le o.ring.zero b).elim (fun g => g) (fun g =>
    have hn : o.lt o.ring.zero (o.ring.neg b) := fun k => g
      (law.le_congr (R.refl _) (R.neg_neg b) (law.neg_nonneg k))
    False.elim (law.mul_pos ha hn (law.le_congr (R.symm (R.mul_neg a b)) law.ring.neg_zero
      (law.neg_le_neg h))))

/-- A common positive left factor may be cancelled from a bound. -/
theorem le_of_mul_le_mul_left {a b c : A} (hc : o.lt o.ring.zero c)
    (h : o.le (o.ring.mul c a) (o.ring.mul c b)) : o.le a b :=
  let R := law.ring
  law.sub_nonneg_iff.mp (law.nonneg_of_mul_nonneg hc (law.le_congr (R.refl _)
    (R.symm (R.trans (R.mul_add c b (o.ring.neg a)) (R.add_congr (R.refl _) (R.mul_neg c a))))
    (law.sub_nonneg_iff.mpr h)))

/-! ### Least, greatest and absolute value -/

/-- The lesser of two elements is the first when it is at most the second, and the second when it
is at most the first. -/
theorem min_cases (a b : A) :
    Or (And (Eq (o.min a b) a) (o.le a b)) (And (Eq (o.min a b) b) (o.le b a)) :=
  Bool.rec (motive := fun t => Eq (o.leTest a b) t →
      Or (And (Eq (Bool.rec (motive := fun _ => A) b a t) a) (o.le a b))
        (And (Eq (Bool.rec (motive := fun _ => A) b a t) b) (o.le b a)))
    (fun e => Or.inr (And.intro rfl (law.le_of_not_le (fun h =>
      Bool.noConfusion (e.symm.trans ((law.leTest_iff a b).mpr h))))))
    (fun e => Or.inl (And.intro rfl ((law.leTest_iff a b).mp e))) (o.leTest a b) rfl

/-- The greater of two elements is the second when the first is at most it, and the first when the
second is at most it. -/
theorem max_cases (a b : A) :
    Or (And (Eq (o.max a b) b) (o.le a b)) (And (Eq (o.max a b) a) (o.le b a)) :=
  Bool.rec (motive := fun t => Eq (o.leTest a b) t →
      Or (And (Eq (Bool.rec (motive := fun _ => A) a b t) b) (o.le a b))
        (And (Eq (Bool.rec (motive := fun _ => A) a b t) a) (o.le b a)))
    (fun e => Or.inr (And.intro rfl (law.le_of_not_le (fun h =>
      Bool.noConfusion (e.symm.trans ((law.leTest_iff a b).mpr h))))))
    (fun e => Or.inl (And.intro rfl ((law.leTest_iff a b).mp e))) (o.leTest a b) rfl

private theorem le_of_eq {a b : A} (h : Eq a b) : o.le a b :=
  Eq.subst (motive := o.le a) h (law.le_refl a)

/-- The lesser of two elements is at most the first. -/
theorem min_le_left (a b : A) : o.le (o.min a b) a :=
  (law.min_cases a b).elim (fun h => law.le_of_eq h.left)
    (fun h => law.le_trans (law.le_of_eq h.left) h.right)

/-- The lesser of two elements is at most the second. -/
theorem min_le_right (a b : A) : o.le (o.min a b) b :=
  (law.min_cases a b).elim (fun h => law.le_trans (law.le_of_eq h.left) h.right)
    (fun h => law.le_of_eq h.left)

/-- A common lower bound is at most the lesser of two elements. -/
theorem le_min {a b c : A} (ha : o.le c a) (hb : o.le c b) : o.le c (o.min a b) :=
  (law.min_cases a b).elim (fun h => law.le_trans ha (law.le_of_eq h.left.symm))
    (fun h => law.le_trans hb (law.le_of_eq h.left.symm))

/-- The first of two elements is at most the greater. -/
theorem le_max_left (a b : A) : o.le a (o.max a b) :=
  (law.max_cases a b).elim (fun h => law.le_trans h.right (law.le_of_eq h.left.symm))
    (fun h => law.le_of_eq h.left.symm)

/-- The second of two elements is at most the greater. -/
theorem le_max_right (a b : A) : o.le b (o.max a b) :=
  (law.max_cases a b).elim (fun h => law.le_of_eq h.left.symm)
    (fun h => law.le_trans h.right (law.le_of_eq h.left.symm))

/-- The greater of two elements is at most each common upper bound. -/
theorem max_le {a b c : A} (ha : o.le a c) (hb : o.le b c) : o.le (o.max a b) c :=
  (law.max_cases a b).elim (fun h => law.le_trans (law.le_of_eq h.left) hb)
    (fun h => law.le_trans (law.le_of_eq h.left) ha)

/-- The lesser of two elements in order is the smaller one. -/
theorem min_eqv_right {a b : A} (h : o.le b a) : o.ring.eqv (o.min a b) b :=
  law.le_antisymm (law.min_le_right a b) (law.le_min h (law.le_refl b))

/-- The lesser of two elements in order is the smaller one. -/
theorem min_eqv_left {a b : A} (h : o.le a b) : o.ring.eqv (o.min a b) a :=
  law.le_antisymm (law.min_le_left a b) (law.le_min (law.le_refl a) h)

/-- The greater of two elements in order is the larger one. -/
theorem max_eqv_left {a b : A} (h : o.le b a) : o.ring.eqv (o.max a b) a :=
  law.le_antisymm (law.max_le (law.le_refl a) h) (law.le_max_left a b)

/-- The greater of two elements in order is the larger one. -/
theorem max_eqv_right {a b : A} (h : o.le a b) : o.ring.eqv (o.max a b) b :=
  law.le_antisymm (law.max_le h (law.le_refl b)) (law.le_max_right a b)

/-- The absolute value of a nonnegative element is the element. -/
theorem abs_of_nonneg {a : A} (h : o.le o.ring.zero a) : o.ring.eqv (o.abs a) a :=
  law.max_eqv_left (law.le_trans (law.le_congr (law.ring.refl _) law.ring.neg_zero
    (law.neg_le_neg h)) h)

/-- The absolute value of a nonpositive element is its negative. -/
theorem abs_of_nonpos {a : A} (h : o.le a o.ring.zero) : o.ring.eqv (o.abs a) (o.ring.neg a) :=
  law.max_eqv_right (law.le_trans h (law.neg_nonneg h))

/-- The absolute value is nonnegative. -/
theorem abs_nonneg (a : A) : o.le o.ring.zero (o.abs a) :=
  (law.le_total o.ring.zero a).elim (fun h => law.le_trans h (law.le_max_left a _))
    (fun h => law.le_trans (law.neg_nonneg h) (law.le_max_right a _))

/-- The absolute value is at most `b` exactly when the element lies between `-b` and `b`. -/
theorem abs_le_iff {a b : A} : Iff (o.le (o.abs a) b) (And (o.le (o.ring.neg b) a) (o.le a b)) :=
  let R := law.ring
  Iff.intro
    (fun h => And.intro (law.le_congr (R.refl _) (R.neg_neg a)
      (law.neg_le_neg (law.le_trans (law.le_max_right a _) h)))
      (law.le_trans (law.le_max_left a _) h))
    (fun h => law.max_le h.right (law.le_congr (R.refl _) (R.neg_neg b) (law.neg_le_neg h.left)))

end Laws

end OrderedRingOps

end Omega
