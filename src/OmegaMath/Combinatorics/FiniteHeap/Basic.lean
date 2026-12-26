/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Matrix.RationalKernelRank

/-!
Omega original.

Heaps, the group attached to a base point, enumerations of finite types, invariance of finite
sums under bijections, and the pigeonhole bound for lists without repetition.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteHeap

open Arithmetic (natEq natEq_cases)
open KernelRank (Row)

variable {X : Type}

/-- The laws of a heap: cancellation on both sides and associativity. -/
structure HeapLaws (op : X → X → X → X) : Prop where
  cancel_left : ∀ x y, Eq (op x x y) y
  cancel_right : ∀ x y, Eq (op x y y) x
  assoc : ∀ a b c d e, Eq (op (op a b c) d e) (op a b (op c d e))

/-- The laws of a group. -/
structure GroupLaws (mul : X → X → X) (one : X) (inv : X → X) : Prop where
  assoc : ∀ a b c, Eq (mul (mul a b) c) (mul a (mul b c))
  one_mul : ∀ a, Eq (mul one a) a
  mul_one : ∀ a, Eq (mul a one) a
  inv_mul : ∀ a, Eq (mul (inv a) a) one
  mul_inv : ∀ a, Eq (mul a (inv a)) one

/-- A heap becomes a group once a base point is chosen. -/
theorem HeapLaws.group {op : X → X → X → X} (h : HeapLaws op) (o : X) :
    GroupLaws (fun x y => op x o y) o (fun x => op o x o) where
  assoc a b c := h.assoc a o b o c
  one_mul := h.cancel_left o
  mul_one a := h.cancel_right a o
  inv_mul a := (h.assoc o a o o a).trans
    ((congrArg (op o a) (h.cancel_left o a)).trans (h.cancel_right o a))
  mul_inv a := (h.assoc a o o a o).symm.trans
    ((congrArg (fun t => op t a o) (h.cancel_right a o)).trans (h.cancel_left a o))

/-- The heap operation is `x y⁻¹ z` in the group at any base point. -/
theorem HeapLaws.op_eq {op : X → X → X → X} (h : HeapLaws op) (o x y z : X) :
    Eq (op x y z) (op (op x o (op o y o)) o z) :=
  ((congrArg (fun t => op t o z) ((h.assoc x o o y o).symm.trans
    (congrArg (fun t => op t y o) (h.cancel_right x o)))).trans
      ((h.assoc x y o o z).trans (congrArg (op x y) (h.cancel_left o z)))).symm

/-- A group with the operation `x y⁻¹ z` is a heap. -/
theorem GroupLaws.heap {mul : X → X → X} {one : X} {inv : X → X} (h : GroupLaws mul one inv) :
    HeapLaws (fun x y z => mul (mul x (inv y)) z) where
  cancel_left x y := (congrArg (fun t => mul t y) (h.mul_inv x)).trans (h.one_mul y)
  cancel_right x y := (h.assoc x (inv y) y).trans
    ((congrArg (mul x) (h.inv_mul y)).trans (h.mul_one x))
  assoc a b c d e := (congrArg (fun t => mul t e) (h.assoc (mul a (inv b)) c (inv d))).trans
    (h.assoc (mul a (inv b)) (mul c (inv d)) e)

/-- Products with a fixed bracketing. -/
inductive Tree (X : Type) where
  | leaf (x : X)
  | node (left right : Tree X)

namespace Tree

def eval (mul : X → X → X) (t : Tree X) : X :=
  Tree.rec (motive := fun _ => X) (fun x => x) (fun _ _ => mul) t

def flatten (t : Tree X) : Row X → Row X :=
  Tree.rec (motive := fun _ => Row X → Row X) Row.cons (fun _ _ f g rest => f (g rest)) t

def product (mul : X → X → X) (one : X) (xs : Row X) : X :=
  Row.rec (motive := fun _ => X) one (fun x _ p => mul x p) xs

end Tree

namespace GroupLaws

variable {mul : X → X → X} {one : X} {inv : X → X} (h : GroupLaws mul one inv)
include h

private theorem eval_flatten (t : Tree X) : ∀ rest : Row X,
    Eq (Tree.product mul one (t.flatten rest)) (mul (t.eval mul) (Tree.product mul one rest)) :=
  Tree.rec (motive := fun t => ∀ rest : Row X, Eq (Tree.product mul one (Tree.flatten t rest))
      (mul (Tree.eval mul t) (Tree.product mul one rest)))
    (fun _ _ => rfl)
    (fun a b iha ihb rest => (iha (b.flatten rest)).trans
      ((congrArg (mul (a.eval mul)) (ihb rest)).trans
        (h.assoc (a.eval mul) (b.eval mul) (Tree.product mul one rest)).symm)) t

/-- Two bracketings of the same word have the same product. -/
theorem word (s t : Tree X) (e : Eq (s.flatten .nil) (t.flatten .nil)) :
    Eq (s.eval mul) (t.eval mul) :=
  have value := fun u : Tree X => (eval_flatten h u .nil).trans (h.mul_one (u.eval mul))
  (value s).symm.trans ((congrArg (Tree.product mul one) e).trans (value t))

theorem left_cancel {a b c : X} (e : Eq (mul a b) (mul a c)) : Eq b c :=
  have undo := fun x => (h.assoc (inv a) a x).symm.trans
    ((congrArg (fun t => mul t x) (h.inv_mul a)).trans (h.one_mul x))
  (undo b).symm.trans ((congrArg (mul (inv a)) e).trans (undo c))

theorem right_cancel {a b c : X} (e : Eq (mul b a) (mul c a)) : Eq b c :=
  have undo := fun x => (h.assoc x a (inv a)).trans
    ((congrArg (mul x) (h.mul_inv a)).trans (h.mul_one x))
  (undo b).symm.trans ((congrArg (fun t => mul t (inv a)) e).trans (undo c))

/-- A factor on the right that changes nothing is the identity. -/
theorem eq_one_of_mul_right {a b : X} (e : Eq (mul a b) a) : Eq b one :=
  h.left_cancel (e.trans (h.mul_one a).symm)

/-- A factor on the left that changes nothing is the identity. -/
theorem eq_one_of_mul_left {a b : X} (e : Eq (mul b a) a) : Eq b one :=
  h.right_cancel (e.trans (h.one_mul a).symm)

/-- Elements whose product is the identity commute. -/
theorem mul_eq_one_comm {a b : X} (e : Eq (mul a b) one) : Eq (mul b a) one :=
  h.left_cancel ((h.assoc a b a).symm.trans
    ((congrArg (fun t => mul t a) e).trans ((h.one_mul a).trans (h.mul_one a).symm)))

end GroupLaws

/-- A numbering of all points of a type by the numbers below `n`. -/
structure Enumeration (X : Type) (n : Nat) where
  point : Nat → X
  index : X → Nat
  index_lt : ∀ x, Nat.lt (index x) n
  point_index : ∀ x, Eq (point (index x)) x
  index_point : ∀ i, Nat.lt i n → Eq (index (point i)) i

/-- Equality of points of an enumerated type can be decided. -/
theorem Enumeration.eq_or_ne {n : Nat} (E : Enumeration X n) (x y : X) :
    Or (Eq x y) (Not (Eq x y)) :=
  natEq_cases (E.index x) (E.index y) (fun _ => Or (Eq x y) (Not (Eq x y)))
    (fun e => Or.inl ((E.point_index x).symm.trans ((congrArg E.point e).trans (E.point_index y))))
    (fun h => Or.inr (fun e => h (congrArg E.index e)))

section Sums

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- The value `a` if two numbers agree, and zero otherwise. -/
def choose (i j : Nat) (a : A) : A := Bool.rec (motive := fun _ => A) r.zero a (natEq i j)

theorem choose_same (i j : Nat) (a : A) (h : Eq i j) : Eq (choose r i j a) a :=
  natEq_cases i j (fun b => Eq (Bool.rec (motive := fun _ => A) r.zero a b) a)
    (fun _ => rfl) (fun g => False.elim (g h))

theorem choose_other (i j : Nat) (a : A) (h : Not (Eq i j)) : Eq (choose r i j a) r.zero :=
  natEq_cases i j (fun b => Eq (Bool.rec (motive := fun _ => A) r.zero a b) r.zero)
    (fun g => False.elim (h g)) (fun _ => rfl)

variable {r} (law : r.Laws)
include law

private theorem eqv_of_eq {a b : A} (h : Eq a b) : r.eqv a b :=
  Eq.subst (motive := fun t => r.eqv a t) h (law.refl a)

/-- A sum over all points of a finite type is unchanged by a bijection. -/
theorem sum_bijection {n : Nat} (E : Enumeration X n) (F : X → A) (s t : X → X)
    (st : ∀ x, Eq (s (t x)) x) (ts : ∀ x, Eq (t (s x)) x) :
    r.eqv (FactorRank.sum r (fun i => F (s (E.point i))) n)
      (FactorRank.sum r (fun i => F (E.point i)) n) :=
  let target := fun i => E.index (s (E.point i))
  let term := fun (i j : Nat) => choose r (target i) j (F (E.point j))
  law.trans (RangeRing.sum_congr r law (fun i => F (s (E.point i)))
      (fun i => FactorRank.sum r (term i) n)
      (fun i => law.symm (law.trans
        (FactorRank.sum_single law (term i) (target i) n (E.index_lt (s (E.point i)))
          (fun _ _ hne => eqv_of_eq law (choose_other r _ _ _ (fun e => hne e.symm))))
        (eqv_of_eq law ((choose_same r _ _ _ rfl).trans
          (congrArg F (E.point_index (s (E.point i)))))))) n)
    (law.trans (FactorRank.sum_comm law term n n)
      (FactorRank.sum_congr_lt law _ (fun j => F (E.point j)) n (fun j hj =>
        let source := E.index (t (E.point j))
        law.trans (FactorRank.sum_single law (fun i => term i j) source n
            (E.index_lt (t (E.point j)))
            (fun i hi hne => eqv_of_eq law (choose_other r _ _ _ (fun e =>
              hne ((E.index_point i hi).symm.trans (congrArg E.index
                ((ts (E.point i)).symm.trans (congrArg t
                  ((E.point_index (s (E.point i))).symm.trans (congrArg E.point e))))))))))
          (eqv_of_eq law (choose_same r _ _ _
            ((congrArg (fun x => E.index (s x)) (E.point_index (t (E.point j)))).trans
              ((congrArg E.index (st (E.point j))).trans (E.index_point j hj))))))))

private theorem delta_sum (n i j : Nat) (hi : Nat.lt i n) :
    r.eqv (FactorRank.sum r (fun k => r.mul (choose r i k r.one) (choose r j k r.one)) n)
      (choose r j i r.one) :=
  law.trans (FactorRank.sum_single law _ i n hi (fun k _ hne =>
      law.trans (law.mul_congr (eqv_of_eq law (choose_other r i k r.one (fun e => hne e.symm)))
        (law.refl (choose r j k r.one))) (law.zero_mul (choose r j k r.one))))
    (law.trans (law.mul_congr (eqv_of_eq law (choose_same r i i r.one rfl))
      (law.refl (choose r j i r.one))) (law.one_mul (choose r j i r.one)))

end Sums

/-- An injective family of `k` points in a type with `n` points has `k ≤ n`. -/
theorem Enumeration.le_of_injective {n : Nat} (E : Enumeration X n) (k : Nat) (v : Nat → X)
    (h : ∀ i j, Nat.lt i k → Nat.lt j k → Eq (v i) (v j) → Eq i j) : Nat.le k n :=
  let r := rationalRing
  let law := rationalRingLaws
  let G := fun i j => choose r j i r.one
  have flip : ∀ i j, Eq (choose r i j r.one) (choose r j i r.one) := fun i j =>
    natEq_cases i j (fun _ => Eq (choose r i j r.one) (choose r j i r.one))
      (fun e => (choose_same r i j r.one e).trans (choose_same r j i r.one e.symm).symm)
      (fun e => (choose_other r i j r.one e).trans
        (choose_other r j i r.one (fun g => e g.symm)).symm)
  have product : ∀ i j, Nat.lt i k →
      r.eqv (FactorRank.sum r (fun l => r.mul (G i l) (G l j)) k) (choose r j i r.one) :=
    fun i j hi => law.trans (RangeRing.sum_congr r law _
      (fun l => r.mul (choose r i l r.one) (choose r j l r.one))
      (fun l => law.mul_congr (eqv_of_eq law (flip l i)) (law.refl (choose r j l r.one))) k)
        (delta_sum law k i j hi)
  FactorRank.le_of_factorization law KernelRank.rational_domain k n
    (fun i l => choose r (E.index (v i)) l r.one) (fun j l => choose r (E.index (v j)) l r.one)
    G G r.one KernelRank.rational_domain.one_ne_zero
    (fun i hi => law.trans (product i i hi) (eqv_of_eq law (choose_same r i i r.one rfl)))
    (fun i j hi _ hne => law.trans (product i j hi)
      (eqv_of_eq law (choose_other r j i r.one (fun e => hne e.symm))))
    (fun i j hi hj => law.symm (law.trans
      (delta_sum law n (E.index (v i)) (E.index (v j)) (E.index_lt (v i)))
      (eqv_of_eq law (natEq_cases j i (fun _ => Eq
          (choose r (E.index (v j)) (E.index (v i)) r.one) (choose r j i r.one))
        (fun e => (choose_same r _ _ r.one (congrArg (fun t => E.index (v t)) e)).trans
          (choose_same r j i r.one e).symm)
        (fun hne => (choose_other r _ _ r.one (fun e => hne (h j i hj hi
          ((E.point_index (v j)).symm.trans
            ((congrArg E.point e).trans (E.point_index (v i))))))).trans
          (choose_other r j i r.one hne).symm)))))

/-- The point occurs in the list. -/
def Mem (x : X) (xs : Row X) : Prop :=
  Row.rec (motive := fun _ => Prop) False (fun y _ rest => Or (Eq x y) rest) xs

/-- No point occurs twice in the list. -/
def Distinct (xs : Row X) : Prop :=
  Row.rec (motive := fun _ => Prop) True (fun x xs rest => And (Not (Mem x xs)) rest) xs

private theorem mem_get (d : X) (xs : Row X) : ∀ i, Nat.lt i xs.length → Mem (xs.get d i) xs :=
  Row.rec (motive := fun xs => ∀ i, Nat.lt i (Row.length xs) → Mem (Row.get d xs i) xs)
    (fun i h => False.elim (Nat.not_succ_le_zero i h))
    (fun y ys ih i => Nat.rec (motive := fun i => Nat.lt i (Row.length ys).succ →
        Mem (Row.get d (Row.cons y ys) i) (Row.cons y ys))
      (fun _ => Or.inl rfl) (fun i _ h => Or.inr (ih i (Nat.le_of_succ_le_succ h))) i) xs

private theorem get_injective (d : X) (xs : Row X) : Distinct xs → ∀ i j,
    Nat.lt i xs.length → Nat.lt j xs.length → Eq (xs.get d i) (xs.get d j) → Eq i j :=
  Row.rec (motive := fun xs => Distinct xs → ∀ i j, Nat.lt i (Row.length xs) →
      Nat.lt j (Row.length xs) → Eq (Row.get d xs i) (Row.get d xs j) → Eq i j)
    (fun _ i _ h => False.elim (Nat.not_succ_le_zero i h))
    (fun y ys ih hd i j => Nat.rec (motive := fun i => Nat.lt i (Row.length ys).succ →
        Nat.lt j (Row.length ys).succ →
          Eq (Row.get d (Row.cons y ys) i) (Row.get d (Row.cons y ys) j) → Eq i j)
      (Nat.rec (motive := fun j => Nat.lt Nat.zero (Row.length ys).succ →
          Nat.lt j (Row.length ys).succ → Eq y (Row.get d (Row.cons y ys) j) → Eq Nat.zero j)
        (fun _ _ _ => rfl)
        (fun j _ _ hj e => False.elim (hd.left (Eq.subst (motive := fun t => Mem t ys) e.symm
          (mem_get d ys j (Nat.le_of_succ_le_succ hj))))) j)
      (fun i _ => Nat.rec (motive := fun j => Nat.lt i.succ (Row.length ys).succ →
          Nat.lt j (Row.length ys).succ → Eq (Row.get d ys i) (Row.get d (Row.cons y ys) j) →
            Eq i.succ j)
        (fun hi _ e => False.elim (hd.left (Eq.subst (motive := fun t => Mem t ys) e
          (mem_get d ys i (Nat.le_of_succ_le_succ hi)))))
        (fun j _ hi hj e => congrArg Nat.succ (ih hd.right i j (Nat.le_of_succ_le_succ hi)
          (Nat.le_of_succ_le_succ hj) e)) j) i) xs

/-- A list without repetition is no longer than the number of points. -/
theorem Enumeration.length_le {n : Nat} (E : Enumeration X n) (xs : Row X) (h : Distinct xs) :
    Nat.le xs.length n :=
  E.le_of_injective xs.length (xs.get (E.point Nat.zero)) (get_injective (E.point Nat.zero) xs h)

theorem Enumeration.mem_or_not {n : Nat} (E : Enumeration X n) (x : X) (xs : Row X) :
    Or (Mem x xs) (Not (Mem x xs)) :=
  Row.rec (motive := fun xs => Or (Mem x xs) (Not (Mem x xs)))
    (Or.inr (fun h => h))
    (fun y _ ih => (E.eq_or_ne x y).elim (fun e => Or.inl (Or.inl e)) (fun hne => ih.elim
      (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (fun g => g.elim hne h)))) xs

/-- A list without repetition that is as long as the number of points contains every point. -/
theorem Enumeration.mem_of_length {n : Nat} (E : Enumeration X n) (xs : Row X)
    (h : Distinct xs) (full : Nat.le n xs.length) (x : X) : Mem x xs :=
  (E.mem_or_not x xs).elim (fun m => m) (fun m =>
    False.elim (Arithmetic.ne_of_lt (Nat.le_trans (Nat.succ_le_succ full)
      (E.length_le (Row.cons x xs) (And.intro m h))) rfl))

end Omega.FiniteHeap
