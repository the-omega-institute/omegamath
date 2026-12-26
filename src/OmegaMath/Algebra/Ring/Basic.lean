/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.QuadraticExt.Ring

/-!
Omega original.

Rings with one, not assumed commutative, whose laws hold up to an equivalence relation that
the operations respect. Taking the relation to be equality gives ordinary rings, and every
commutative ring interpreted by `CommRingOps` is an instance.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- The operations of a ring with one whose elements are compared by `relation`. The constant
at `false` is zero and the constant at `true` is one. -/
structure RingOps (A : Type u) (relation : A → A → Prop) where
  constant : Bool → A
  add : A → A → A
  mul : A → A → A
  neg : A → A

namespace RingOps

variable {A : Type u} {relation : A → A → Prop} (R : RingOps A relation)

/-- The relation by which elements are compared. -/
def eqv (_ : RingOps A relation) : A → A → Prop := relation

/-- The zero element. -/
def zero : A := R.constant .false

/-- The unit element. -/
def one : A := R.constant .true

/-- The difference `a - b`. -/
def sub (a b : A) : A := R.add a (R.neg b)

/-- The ring laws up to `relation`: the relation is an equivalence that sums and products
respect, addition is a commutative group, multiplication is associative with a two-sided
unit, and multiplication distributes over addition on both sides. -/
def Laws : Prop :=
  And (And (∀ a, R.eqv a a)
      (And (∀ a b, R.eqv a b → R.eqv b a) (∀ a b c, R.eqv a b → R.eqv b c → R.eqv a c)))
    (And (And (∀ a b c d, R.eqv a b → R.eqv c d → R.eqv (R.add a c) (R.add b d))
        (∀ a b c d, R.eqv a b → R.eqv c d → R.eqv (R.mul a c) (R.mul b d)))
      (And (And (∀ a b, R.eqv (R.add a b) (R.add b a))
          (And (∀ a b c, R.eqv (R.add (R.add a b) c) (R.add a (R.add b c)))
            (And (∀ a, R.eqv (R.add a R.zero) a) (∀ a, R.eqv (R.add a (R.neg a)) R.zero))))
        (And (And (∀ a b c, R.eqv (R.mul (R.mul a b) c) (R.mul a (R.mul b c)))
            (And (∀ a, R.eqv (R.mul R.one a) a) (∀ a, R.eqv (R.mul a R.one) a)))
          (And (∀ a b c, R.eqv (R.mul a (R.add b c)) (R.add (R.mul a b) (R.mul a c)))
            (∀ a b c, R.eqv (R.mul (R.add a b) c) (R.add (R.mul a c) (R.mul b c)))))))

namespace Laws

variable {R} (law : R.Laws)
include law

/-- Every element is related to itself. -/
theorem refl (a : A) : R.eqv a a := law.left.left a

/-- The comparison of elements is symmetric. -/
theorem symm {a b : A} (h : R.eqv a b) : R.eqv b a := law.left.right.left a b h

/-- The comparison of elements is transitive. -/
theorem trans {a b c : A} (h : R.eqv a b) (g : R.eqv b c) : R.eqv a c :=
  law.left.right.right a b c h g

/-- Sums of related terms are related. -/
theorem add_congr {a b c d : A} (h : R.eqv a b) (g : R.eqv c d) :
    R.eqv (R.add a c) (R.add b d) :=
  law.right.left.left a b c d h g

/-- Products of related factors are related. -/
theorem mul_congr {a b c d : A} (h : R.eqv a b) (g : R.eqv c d) :
    R.eqv (R.mul a c) (R.mul b d) :=
  law.right.left.right a b c d h g

/-- Addition is commutative. -/
theorem add_comm (a b : A) : R.eqv (R.add a b) (R.add b a) := law.right.right.left.left a b

/-- Addition is associative. -/
theorem add_assoc (a b c : A) : R.eqv (R.add (R.add a b) c) (R.add a (R.add b c)) :=
  law.right.right.left.right.left a b c

/-- Zero is neutral on the right. -/
theorem add_zero (a : A) : R.eqv (R.add a R.zero) a := law.right.right.left.right.right.left a

/-- An element plus its negative is zero. -/
theorem add_neg (a : A) : R.eqv (R.add a (R.neg a)) R.zero :=
  law.right.right.left.right.right.right a

/-- Multiplication is associative. -/
theorem mul_assoc (a b c : A) : R.eqv (R.mul (R.mul a b) c) (R.mul a (R.mul b c)) :=
  law.right.right.right.left.left a b c

/-- One is neutral on the left. -/
theorem one_mul (a : A) : R.eqv (R.mul R.one a) a := law.right.right.right.left.right.left a

/-- One is neutral on the right. -/
theorem mul_one (a : A) : R.eqv (R.mul a R.one) a := law.right.right.right.left.right.right a

/-- Multiplication distributes over a sum on the right. -/
theorem mul_add (a b c : A) : R.eqv (R.mul a (R.add b c)) (R.add (R.mul a b) (R.mul a c)) :=
  law.right.right.right.right.left a b c

/-- Multiplication distributes over a sum on the left. -/
theorem add_mul (a b c : A) : R.eqv (R.mul (R.add a b) c) (R.add (R.mul a c) (R.mul b c)) :=
  law.right.right.right.right.right a b c

/-- Two elements related to a third are related. -/
theorem trans_symm {a b c : A} (h : R.eqv a c) (g : R.eqv b c) : R.eqv a b :=
  law.trans h (law.symm g)

/-- Two elements to which a third is related are related. -/
theorem symm_trans {a b c : A} (h : R.eqv c a) (g : R.eqv c b) : R.eqv a b :=
  law.trans (law.symm h) g

/-- Related elements stay related after adding the same element on the left. -/
theorem add_left (a : A) {b c : A} (h : R.eqv b c) : R.eqv (R.add a b) (R.add a c) :=
  law.add_congr (law.refl a) h

/-- Related elements stay related after adding the same element on the right. -/
theorem add_right {a b : A} (h : R.eqv a b) (c : A) : R.eqv (R.add a c) (R.add b c) :=
  law.add_congr h (law.refl c)

/-- Related elements stay related after multiplying by the same element on the left. -/
theorem mul_left (a : A) {b c : A} (h : R.eqv b c) : R.eqv (R.mul a b) (R.mul a c) :=
  law.mul_congr (law.refl a) h

/-- Related elements stay related after multiplying by the same element on the right. -/
theorem mul_right {a b : A} (h : R.eqv a b) (c : A) : R.eqv (R.mul a c) (R.mul b c) :=
  law.mul_congr h (law.refl c)

/-- Zero is neutral on the left. -/
theorem zero_add (a : A) : R.eqv (R.add R.zero a) a :=
  law.trans (law.add_comm R.zero a) (law.add_zero a)

/-- The negative of an element plus the element is zero. -/
theorem neg_add_self (a : A) : R.eqv (R.add (R.neg a) a) R.zero :=
  law.trans (law.add_comm (R.neg a) a) (law.add_neg a)

/-- A negative followed by its element cancels at the left of a sum. -/
theorem neg_add_cancel_left (a b : A) : R.eqv (R.add (R.neg a) (R.add a b)) b :=
  law.trans (law.symm (law.add_assoc (R.neg a) a b))
    (law.trans (law.add_right (law.neg_add_self a) b) (law.zero_add b))

/-- A common left term can be cancelled. -/
theorem add_left_cancel {a b c : A} (h : R.eqv (R.add a b) (R.add a c)) : R.eqv b c :=
  law.symm_trans (law.neg_add_cancel_left a b)
    (law.trans (law.add_left (R.neg a) h) (law.neg_add_cancel_left a c))

/-- A common right term can be cancelled. -/
theorem add_right_cancel {a b c : A} (h : R.eqv (R.add a c) (R.add b c)) : R.eqv a b :=
  law.add_left_cancel (law.trans (law.add_comm c a) (law.trans h (law.add_comm b c)))

/-- Adding an element on the left changes nothing exactly when the element is zero. -/
theorem add_eq_right_iff (a b : A) : Iff (R.eqv (R.add a b) b) (R.eqv a R.zero) :=
  Iff.intro (fun h => law.add_right_cancel (law.trans_symm h (law.zero_add b)))
    (fun h => law.trans (law.add_right h b) (law.zero_add b))

/-- An element whose sum with `a` is zero is the negative of `a`. -/
theorem eq_neg_of_add_eq_zero {a b : A} (h : R.eqv (R.add a b) R.zero) : R.eqv b (R.neg a) :=
  law.add_left_cancel (law.trans_symm h (law.add_neg a))

/-- Negatives of related elements are related. -/
theorem neg_congr {a b : A} (h : R.eqv a b) : R.eqv (R.neg a) (R.neg b) :=
  law.eq_neg_of_add_eq_zero (law.trans (law.add_right (law.symm h) (R.neg a)) (law.add_neg a))

/-- A product with zero on the right is zero. -/
theorem mul_zero (a : A) : R.eqv (R.mul a R.zero) R.zero :=
  (law.add_eq_right_iff (R.mul a R.zero) (R.mul a R.zero)).mp
    (law.symm_trans (law.mul_add a R.zero R.zero) (law.mul_left a (law.add_zero R.zero)))

/-- A product with zero on the left is zero. -/
theorem zero_mul (a : A) : R.eqv (R.mul R.zero a) R.zero :=
  (law.add_eq_right_iff (R.mul R.zero a) (R.mul R.zero a)).mp
    (law.symm_trans (law.add_mul R.zero R.zero a) (law.mul_right (law.add_zero R.zero) a))

/-- The negative of zero is zero. -/
theorem neg_zero : R.eqv (R.neg R.zero) R.zero :=
  law.symm (law.eq_neg_of_add_eq_zero (law.add_zero R.zero))

/-- The negative of the negative of an element is the element. -/
theorem neg_neg (a : A) : R.eqv (R.neg (R.neg a)) a :=
  law.symm (law.eq_neg_of_add_eq_zero (law.neg_add_self a))

/-- Two pairs of terms can be regrouped by exchanging the middle terms. -/
theorem add_add_add_comm (a b c d : A) :
    R.eqv (R.add (R.add a b) (R.add c d)) (R.add (R.add a c) (R.add b d)) :=
  law.trans (law.add_assoc a b (R.add c d))
    (law.trans (law.add_left a (law.trans (law.symm (law.add_assoc b c d))
      (law.trans (law.add_right (law.add_comm b c) d) (law.add_assoc c b d))))
      (law.symm (law.add_assoc a c (R.add b d))))

/-- The negative of a sum is the sum of the negatives. -/
theorem neg_add (a b : A) : R.eqv (R.neg (R.add a b)) (R.add (R.neg a) (R.neg b)) :=
  law.symm (law.eq_neg_of_add_eq_zero
    (law.trans (law.add_add_add_comm a b (R.neg a) (R.neg b))
      (law.trans (law.add_congr (law.add_neg a) (law.add_neg b)) (law.add_zero R.zero))))

/-- A negative right factor makes the product negative. -/
theorem mul_neg (a b : A) : R.eqv (R.mul a (R.neg b)) (R.neg (R.mul a b)) :=
  law.eq_neg_of_add_eq_zero (law.symm_trans (law.mul_add a b (R.neg b))
    (law.trans (law.mul_left a (law.add_neg b)) (law.mul_zero a)))

/-- A negative left factor makes the product negative. -/
theorem neg_mul (a b : A) : R.eqv (R.mul (R.neg a) b) (R.neg (R.mul a b)) :=
  law.eq_neg_of_add_eq_zero (law.symm_trans (law.add_mul a (R.neg a) b)
    (law.trans (law.mul_right (law.add_neg a) b) (law.zero_mul b)))

/-- Differences of related elements are related. -/
theorem sub_congr {a b c d : A} (h : R.eqv a b) (g : R.eqv c d) :
    R.eqv (R.sub a c) (R.sub b d) :=
  law.add_congr h (law.neg_congr g)

/-- Subtracting an element and adding it back changes nothing. -/
theorem sub_add_cancel (a b : A) : R.eqv (R.add (R.sub a b) b) a :=
  law.trans (law.add_assoc a (R.neg b) b)
    (law.trans (law.add_left a (law.neg_add_self b)) (law.add_zero a))

/-- Adding an element and subtracting it again changes nothing. -/
theorem add_sub_cancel (a b : A) : R.eqv (R.sub (R.add a b) b) a :=
  law.trans (law.add_assoc a b (R.neg b))
    (law.trans (law.add_left a (law.add_neg b)) (law.add_zero a))

/-- An element plus the difference from it to another element is the other element. -/
theorem add_sub_cancel_left (a b : A) : R.eqv (R.add a (R.sub b a)) b :=
  law.trans (law.add_comm a (R.sub b a)) (law.sub_add_cancel b a)

/-- A sum equals `c` exactly when its first term is `c` minus the second. -/
theorem add_eq_iff_eq_sub (a b c : A) : Iff (R.eqv (R.add a b) c) (R.eqv a (R.sub c b)) :=
  Iff.intro
    (fun h => law.symm_trans (law.add_sub_cancel a b) (law.sub_congr h (law.refl b)))
    (fun h => law.trans (law.add_right h b) (law.sub_add_cancel c b))

/-- A difference is zero exactly when the two elements are equal. -/
theorem sub_eq_zero_iff (a b : A) : Iff (R.eqv (R.sub a b) R.zero) (R.eqv a b) :=
  Iff.intro
    (fun h => law.add_right_cancel (c := R.neg b) (law.trans_symm h (law.add_neg b)))
    (fun h => law.trans (law.add_right h (R.neg b)) (law.add_neg b))

/-- Multiplication distributes over a difference on the right. -/
theorem mul_sub (a b c : A) : R.eqv (R.mul a (R.sub b c)) (R.sub (R.mul a b) (R.mul a c)) :=
  law.trans (law.mul_add a b (R.neg c)) (law.add_left (R.mul a b) (law.mul_neg a c))

/-- Multiplication distributes over a difference on the left. -/
theorem sub_mul (a b c : A) : R.eqv (R.mul (R.sub a b) c) (R.sub (R.mul a c) (R.mul b c)) :=
  law.trans (law.add_mul a (R.neg b) c) (law.add_left (R.mul a c) (law.neg_mul b c))

/-- Multiplying by `1 - a` on the left subtracts the product with `a`. -/
theorem one_sub_mul (a b : A) : R.eqv (R.mul (R.sub R.one a) b) (R.sub b (R.mul a b)) :=
  law.trans (law.sub_mul R.one a b) (law.add_right (law.one_mul b) (R.neg (R.mul a b)))

/-- Multiplying by `1 - b` on the right subtracts the product with `b`. -/
theorem mul_one_sub (a b : A) : R.eqv (R.mul a (R.sub R.one b)) (R.sub a (R.mul a b)) :=
  law.trans (law.mul_sub a R.one b) (law.add_right (law.mul_one a) (R.neg (R.mul a b)))

/-- Taking the difference from an element twice returns the start. -/
theorem sub_sub_self (a b : A) : R.eqv (R.sub a (R.sub a b)) b :=
  law.trans (law.add_left a (law.trans (law.neg_add a (R.neg b))
      (law.add_left (R.neg a) (law.neg_neg b))))
    (law.trans (law.symm (law.add_assoc a (R.neg a) b))
      (law.trans (law.add_right (law.add_neg a) b) (law.zero_add b)))

/-- Subtracting zero changes nothing. -/
theorem sub_zero (a : A) : R.eqv (R.sub a R.zero) a :=
  law.trans (law.add_left a law.neg_zero) (law.add_zero a)

end Laws
end RingOps

namespace CommRingOps

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- A commutative ring seen as a ring, with the same operations. -/
def toRingOps : RingOps A relation := ⟨r.constant, r.add, r.mul, r.neg⟩

variable {r}

/-- The operations of a commutative ring satisfy the ring laws. -/
theorem Laws.toRingLaws (law : r.Laws) : r.toRingOps.Laws :=
  And.intro (And.intro law.refl (And.intro (fun _ _ h => law.symm h)
      (fun _ _ _ h g => law.trans h g)))
    (And.intro (And.intro (fun _ _ _ _ h g => law.add_congr h g)
        (fun _ _ _ _ h g => law.mul_congr h g))
      (And.intro (And.intro law.add_comm (And.intro law.add_assoc
          (And.intro law.add_zero law.add_neg)))
        (And.intro (And.intro law.mul_assoc (And.intro law.one_mul law.mul_one))
          (And.intro law.mul_add law.add_mul))))

end CommRingOps
end Omega
