/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaInit.Data.Nat.Basic
public import OmegaMath.Algebra.BigOperators.Range
public import OmegaMath.Algebra.QuadraticExt.Ring

/-!
Omega original.

Commutative semirings whose laws hold up to an equivalence relation that the operations respect.
No element is required to have a negative, so the natural numbers are an instance; every
commutative ring interpreted by `CommRingOps` is an instance as well.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- The operations of a commutative semiring whose elements are compared by `relation`. The
constant at `false` is zero and the constant at `true` is one. -/
structure CommSemiringOps (A : Type u) (relation : A → A → Prop) where
  constant : Bool → A
  add : A → A → A
  mul : A → A → A

namespace CommSemiringOps

variable {A : Type u} {relation : A → A → Prop} (R : CommSemiringOps A relation)

/-- The relation by which elements are compared. -/
def eqv (_ : CommSemiringOps A relation) : A → A → Prop := relation

/-- The zero element. -/
def zero : A := R.constant .false

/-- The unit element. -/
def one : A := R.constant .true

/-- The finite sum of `f i` over `i < n`. -/
def sum (f : Nat → A) (n : Nat) : A := sumRange R.zero R.add f n

/-- The natural power `a ^ n`. -/
def pow (a : A) (n : Nat) : A :=
  Nat.rec (motive := fun _ => A) R.one (fun _ power => R.mul a power) n

/-- The natural multiple `a + ... + a` with `n` terms. -/
def nsmul (n : Nat) (a : A) : A :=
  Nat.rec (motive := fun _ => A) R.zero (fun _ previous => R.add previous a) n

/-- The commutative semiring laws up to `relation`: the relation is an equivalence that sums and
products respect, addition and multiplication are commutative and associative with neutral
elements zero and one, a product with zero is zero, and multiplication distributes over sums. -/
def Laws : Prop :=
  And (And (∀ a, R.eqv a a)
      (And (∀ a b, R.eqv a b → R.eqv b a) (∀ a b c, R.eqv a b → R.eqv b c → R.eqv a c)))
    (And (And (∀ a b c d, R.eqv a b → R.eqv c d → R.eqv (R.add a c) (R.add b d))
        (∀ a b c d, R.eqv a b → R.eqv c d → R.eqv (R.mul a c) (R.mul b d)))
      (And (And (∀ a b, R.eqv (R.add a b) (R.add b a))
          (And (∀ a b c, R.eqv (R.add (R.add a b) c) (R.add a (R.add b c)))
            (∀ a, R.eqv (R.add a R.zero) a)))
        (And (And (∀ a b, R.eqv (R.mul a b) (R.mul b a))
            (And (∀ a b c, R.eqv (R.mul (R.mul a b) c) (R.mul a (R.mul b c)))
              (∀ a, R.eqv (R.mul a R.one) a)))
          (And (∀ a, R.eqv (R.mul a R.zero) R.zero)
            (∀ a b c, R.eqv (R.mul a (R.add b c)) (R.add (R.mul a b) (R.mul a c)))))))

/-- The power with exponent one higher is `a` times the power. -/
theorem pow_succ (a : A) (n : Nat) : Eq (R.pow a n.succ) (R.mul a (R.pow a n)) := rfl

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

/-- Equal elements are related. -/
theorem of_eq {a b : A} (h : Eq a b) : R.eqv a b :=
  Eq.subst (motive := R.eqv a) h (law.refl a)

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
theorem add_zero (a : A) : R.eqv (R.add a R.zero) a := law.right.right.left.right.right a

/-- Multiplication is commutative. -/
theorem mul_comm (a b : A) : R.eqv (R.mul a b) (R.mul b a) :=
  law.right.right.right.left.left a b

/-- Multiplication is associative. -/
theorem mul_assoc (a b c : A) : R.eqv (R.mul (R.mul a b) c) (R.mul a (R.mul b c)) :=
  law.right.right.right.left.right.left a b c

/-- One is neutral on the right. -/
theorem mul_one (a : A) : R.eqv (R.mul a R.one) a := law.right.right.right.left.right.right a

/-- A product with zero on the right is zero. -/
theorem mul_zero (a : A) : R.eqv (R.mul a R.zero) R.zero :=
  law.right.right.right.right.left a

/-- Multiplication distributes over a sum on the right. -/
theorem mul_add (a b c : A) : R.eqv (R.mul a (R.add b c)) (R.add (R.mul a b) (R.mul a c)) :=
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

/-- One is neutral on the left. -/
theorem one_mul (a : A) : R.eqv (R.mul R.one a) a :=
  law.trans (law.mul_comm R.one a) (law.mul_one a)

/-- A product with zero on the left is zero. -/
theorem zero_mul (a : A) : R.eqv (R.mul R.zero a) R.zero :=
  law.trans (law.mul_comm R.zero a) (law.mul_zero a)

/-- Multiplication distributes over a sum on the left. -/
theorem add_mul (a b c : A) : R.eqv (R.mul (R.add a b) c) (R.add (R.mul a c) (R.mul b c)) :=
  law.trans (law.mul_comm (R.add a b) c)
    (law.trans (law.mul_add c a b) (law.add_congr (law.mul_comm c a) (law.mul_comm c b)))

/-- A sum of two elements related to zero is zero. -/
theorem add_eq_zero {a b : A} (h : R.eqv a R.zero) (g : R.eqv b R.zero) :
    R.eqv (R.add a b) R.zero :=
  law.trans (law.add_congr h g) (law.add_zero R.zero)

/-- A term related to zero can be dropped at the left of a sum. -/
theorem add_of_left_zero {a : A} (h : R.eqv a R.zero) (b : A) : R.eqv (R.add a b) b :=
  law.trans (law.add_right h b) (law.zero_add b)

/-- A term related to zero can be dropped at the right of a sum. -/
theorem add_of_right_zero (a : A) {b : A} (h : R.eqv b R.zero) : R.eqv (R.add a b) a :=
  law.trans (law.add_left a h) (law.add_zero a)

/-- A product is zero when its left factor is. -/
theorem mul_of_left_zero {a : A} (h : R.eqv a R.zero) (b : A) : R.eqv (R.mul a b) R.zero :=
  law.trans (law.mul_right h b) (law.zero_mul b)

/-- A product is zero when its right factor is. -/
theorem mul_of_right_zero (a : A) {b : A} (h : R.eqv b R.zero) : R.eqv (R.mul a b) R.zero :=
  law.trans (law.mul_left a h) (law.mul_zero a)

/-- Two pairs of terms can be regrouped by exchanging the middle terms. -/
theorem add_add_add_comm (a b c d : A) :
    R.eqv (R.add (R.add a b) (R.add c d)) (R.add (R.add a c) (R.add b d)) :=
  law.trans (law.add_assoc a b (R.add c d))
    (law.trans (law.add_left a (law.trans (law.symm (law.add_assoc b c d))
      (law.trans (law.add_right (law.add_comm b c) d) (law.add_assoc c b d))))
      (law.symm (law.add_assoc a c (R.add b d))))

/-- The first two factors of a nested product can be exchanged. -/
theorem mul_left_comm (a b c : A) : R.eqv (R.mul a (R.mul b c)) (R.mul b (R.mul a c)) :=
  law.symm_trans (law.mul_assoc a b c)
    (law.trans (law.mul_right (law.mul_comm a b) c) (law.mul_assoc b a c))

/-! ### Finite sums -/

/-- Finite sums of related terms are related. -/
theorem sum_congr {f g : Nat → A} (n : Nat) (h : ∀ i, Nat.lt i n → R.eqv (f i) (g i)) :
    R.eqv (R.sum f n) (R.sum g n) :=
  Nat.rec (motive := fun n => (∀ i, Nat.lt i n → R.eqv (f i) (g i)) →
      R.eqv (R.sum f n) (R.sum g n))
    (fun _ => law.refl R.zero)
    (fun n ih h => law.add_congr (ih (fun i hi => h i (Nat.le.step hi)))
      (h n (Nat.le_refl n.succ))) n h

/-- A finite sum of zeros is zero. -/
theorem sum_eq_zero {f : Nat → A} (n : Nat) (h : ∀ i, Nat.lt i n → R.eqv (f i) R.zero) :
    R.eqv (R.sum f n) R.zero :=
  Nat.rec (motive := fun n => (∀ i, Nat.lt i n → R.eqv (f i) R.zero) →
      R.eqv (R.sum f n) R.zero)
    (fun _ => law.refl R.zero)
    (fun n ih h => law.add_eq_zero (ih (fun i hi => h i (Nat.le.step hi)))
      (h n (Nat.le_refl n.succ))) n h

/-- The first term can be split off a finite sum. -/
theorem sum_succ_head (f : Nat → A) (n : Nat) :
    R.eqv (R.sum f n.succ) (R.add (f Nat.zero) (R.sum (fun i => f i.succ) n)) :=
  Nat.rec (motive := fun n =>
      R.eqv (R.sum f n.succ) (R.add (f Nat.zero) (R.sum (fun i => f i.succ) n)))
    (law.add_comm R.zero (f Nat.zero))
    (fun n ih => law.trans (law.add_right ih (f n.succ))
      (law.add_assoc (f Nat.zero) (R.sum (fun i => f i.succ) n) (f n.succ))) n

/-- A common left factor can be moved out of a finite sum. -/
theorem mul_sum (a : A) (f : Nat → A) (n : Nat) :
    R.eqv (R.mul a (R.sum f n)) (R.sum (fun i => R.mul a (f i)) n) :=
  Nat.rec (motive := fun n =>
      R.eqv (R.mul a (R.sum f n)) (R.sum (fun i => R.mul a (f i)) n))
    (law.mul_zero a)
    (fun n ih => law.trans (law.mul_add a (R.sum f n) (f n))
      (law.add_right ih (R.mul a (f n)))) n

/-- Terms that are zero can be dropped at the end of a finite sum. -/
theorem sum_add_of_zero {f : Nat → A} (m : Nat)
    (h : ∀ i, Nat.le m i → R.eqv (f i) R.zero) (n : Nat) :
    R.eqv (R.sum f (m.add n)) (R.sum f m) :=
  Nat.rec (motive := fun n => R.eqv (R.sum f (m.add n)) (R.sum f m))
    (law.refl (R.sum f m))
    (fun n ih => law.trans (law.add_of_right_zero (R.sum f (m.add n))
      (h (m.add n) (Nat.le_add_right m n))) ih) n

/-! ### Powers and natural multiples -/

/-- Powers of related elements are related. -/
theorem pow_congr {a b : A} (h : R.eqv a b) (n : Nat) : R.eqv (R.pow a n) (R.pow b n) :=
  Nat.rec (motive := fun n => R.eqv (R.pow a n) (R.pow b n)) (law.refl R.one)
    (fun _ ih => law.mul_congr h ih) n

/-- Natural multiples of related elements are related. -/
theorem nsmul_congr (n : Nat) {a b : A} (h : R.eqv a b) :
    R.eqv (R.nsmul n a) (R.nsmul n b) :=
  Nat.rec (motive := fun n => R.eqv (R.nsmul n a) (R.nsmul n b)) (law.refl R.zero)
    (fun _ ih => law.add_congr ih h) n

/-- A natural multiple of zero is zero. -/
theorem nsmul_zero (n : Nat) {a : A} (h : R.eqv a R.zero) : R.eqv (R.nsmul n a) R.zero :=
  Nat.rec (motive := fun n => R.eqv (R.nsmul n a) R.zero) (law.refl R.zero)
    (fun _ ih => law.add_eq_zero ih h) n

/-- A multiple by a sum is the sum of the multiples. -/
theorem add_nsmul (m n : Nat) (a : A) :
    R.eqv (R.nsmul (m.add n) a) (R.add (R.nsmul m a) (R.nsmul n a)) :=
  Nat.rec (motive := fun n =>
      R.eqv (R.nsmul (m.add n) a) (R.add (R.nsmul m a) (R.nsmul n a)))
    (law.symm (law.add_zero (R.nsmul m a)))
    (fun n ih => law.trans (law.add_right ih a)
      (law.add_assoc (R.nsmul m a) (R.nsmul n a) a)) n

/-- A natural multiple of a sum is the sum of the multiples. -/
theorem nsmul_add (n : Nat) (a b : A) :
    R.eqv (R.nsmul n (R.add a b)) (R.add (R.nsmul n a) (R.nsmul n b)) :=
  Nat.rec (motive := fun n =>
      R.eqv (R.nsmul n (R.add a b)) (R.add (R.nsmul n a) (R.nsmul n b)))
    (law.symm (law.add_zero R.zero))
    (fun n ih => law.trans (law.add_right ih (R.add a b))
      (law.add_add_add_comm (R.nsmul n a) (R.nsmul n b) a b)) n

/-- A natural multiple of a product is the product with the multiple of the right factor. -/
theorem nsmul_mul_right (n : Nat) (c a : A) :
    R.eqv (R.nsmul n (R.mul c a)) (R.mul c (R.nsmul n a)) :=
  Nat.rec (motive := fun n => R.eqv (R.nsmul n (R.mul c a)) (R.mul c (R.nsmul n a)))
    (law.symm (law.mul_zero c))
    (fun n ih => law.trans (law.add_right ih (R.mul c a))
      (law.symm (law.mul_add c (R.nsmul n a) a))) n

end Laws

/-! ### Homomorphisms -/

/-- A map between two commutative semirings that respects their relations and preserves zero,
one, sums and products. -/
def IsHom {B : Type v} {relation' : B → B → Prop} (S : CommSemiringOps B relation')
    (f : A → B) : Prop :=
  And (∀ a b, R.eqv a b → S.eqv (f a) (f b))
    (And (And (S.eqv (f R.zero) S.zero) (S.eqv (f R.one) S.one))
      (And (∀ a b, S.eqv (f (R.add a b)) (S.add (f a) (f b)))
        (∀ a b, S.eqv (f (R.mul a b)) (S.mul (f a) (f b)))))

/-- The identity map is a homomorphism. -/
theorem isHom_id (law : R.Laws) : R.IsHom R (fun a => a) :=
  And.intro (fun _ _ h => h) (And.intro (And.intro (law.refl R.zero) (law.refl R.one))
    (And.intro (fun a b => law.refl (R.add a b)) (fun a b => law.refl (R.mul a b))))

namespace IsHom

variable {R} {B : Type v} {relation' : B → B → Prop} {S : CommSemiringOps B relation'}
variable {f : A → B} (hf : R.IsHom S f)
include hf

/-- A homomorphism sends related elements to related elements. -/
theorem congr {a b : A} (h : R.eqv a b) : S.eqv (f a) (f b) := hf.left a b h

/-- A homomorphism sends zero to zero. -/
theorem map_zero : S.eqv (f R.zero) S.zero := hf.right.left.left

/-- A homomorphism sends one to one. -/
theorem map_one : S.eqv (f R.one) S.one := hf.right.left.right

/-- A homomorphism preserves sums. -/
theorem map_add (a b : A) : S.eqv (f (R.add a b)) (S.add (f a) (f b)) := hf.right.right.left a b

/-- A homomorphism preserves products. -/
theorem map_mul (a b : A) : S.eqv (f (R.mul a b)) (S.mul (f a) (f b)) := hf.right.right.right a b

/-- A homomorphism preserves natural multiples. -/
theorem map_nsmul (law : S.Laws) (n : Nat) (a : A) :
    S.eqv (f (R.nsmul n a)) (S.nsmul n (f a)) :=
  Nat.rec (motive := fun n => S.eqv (f (R.nsmul n a)) (S.nsmul n (f a))) hf.map_zero
    (fun n ih => law.trans (hf.map_add (R.nsmul n a) a) (law.add_right ih (f a))) n

/-- The composite of two homomorphisms is a homomorphism. -/
theorem comp {C : Type w} {relation'' : C → C → Prop} {T : CommSemiringOps C relation''}
    {g : B → C} (hg : S.IsHom T g) (law : T.Laws) : R.IsHom T (fun a => g (f a)) :=
  And.intro (fun _ _ h => hg.congr (hf.congr h))
    (And.intro
      (And.intro (law.trans (hg.congr hf.map_zero) hg.map_zero)
        (law.trans (hg.congr hf.map_one) hg.map_one))
      (And.intro (fun a b => law.trans (hg.congr (hf.map_add a b)) (hg.map_add (f a) (f b)))
        (fun a b => law.trans (hg.congr (hf.map_mul a b)) (hg.map_mul (f a) (f b)))))

end IsHom

end CommSemiringOps

namespace CommRingOps

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- A commutative ring seen as a commutative semiring, with the same operations. -/
def toCommSemiringOps : CommSemiringOps A relation := ⟨r.constant, r.add, r.mul⟩

variable {r}

/-- The operations of a commutative ring satisfy the commutative semiring laws. -/
theorem Laws.toCommSemiringLaws (law : r.Laws) : r.toCommSemiringOps.Laws :=
  And.intro (And.intro law.refl (And.intro (fun _ _ h => law.symm h)
      (fun _ _ _ h g => law.trans h g)))
    (And.intro (And.intro (fun _ _ _ _ h g => law.add_congr h g)
        (fun _ _ _ _ h g => law.mul_congr h g))
      (And.intro (And.intro law.add_comm (And.intro law.add_assoc law.add_zero))
        (And.intro (And.intro law.mul_comm (And.intro law.mul_assoc law.mul_one))
          (And.intro law.mul_zero law.mul_add))))

end CommRingOps

/-- The natural numbers with their addition and multiplication, compared by equality. -/
def natSemiring : CommSemiringOps Nat Eq where
  constant := fun flag => Bool.rec Nat.zero Nat.zero.succ flag
  add := Nat.add
  mul := Nat.mul

/-- The natural numbers form a commutative semiring. -/
theorem natSemiringLaws : natSemiring.Laws :=
  And.intro (And.intro (fun _ => rfl) (And.intro (fun _ _ h => h.symm)
      (fun _ _ _ h g => h.trans g)))
    (And.intro (And.intro (fun _ _ _ _ h g => Eq.map₂ Nat.add h g)
        (fun _ _ _ _ h g => Eq.map₂ Nat.mul h g))
      (And.intro (And.intro Nat.add_comm (And.intro Nat.add_assoc (fun _ => rfl)))
        (And.intro (And.intro Nat.mul_comm (And.intro Nat.mul_assoc Nat.mul_one))
          (And.intro Nat.mul_zero Nat.mul_add))))

end Omega
