/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.QuadraticExt.Operations
public import OmegaMath.Arithmetic.Euclidean.Division

/-!
Omega original.

Elements of finite order in a commutative ring, and the order as the least positive exponent whose
power is one.
-/

noncomputable section

@[expose] public section

namespace Omega.CommRingOps

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- Some positive power of the element is one. -/
def IsOfFinOrder (x : A) : Prop :=
  Exists fun n => And (Nat.lt Nat.zero n) (r.eqv (r.powNat x n) r.one)

/-- The number `n` is the least positive exponent whose power of the element is one. -/
def HasOrder (x : A) (n : Nat) : Prop :=
  And (Nat.lt Nat.zero n) (And (r.eqv (r.powNat x n) r.one)
    (∀ m, Nat.lt Nat.zero m → r.eqv (r.powNat x m) r.one → Nat.le n m))

variable {r} {x : A}

/-- An element with an order has finite order. -/
theorem HasOrder.isOfFinOrder {n : Nat} (h : r.HasOrder x n) : r.IsOfFinOrder x :=
  Exists.intro n (And.intro h.left h.right.left)

/-- An element has at most one order. -/
theorem HasOrder.unique {m n : Nat} (h : r.HasOrder x m) (g : r.HasOrder x n) : Eq m n :=
  Nat.le_antisymm (h.right.right n g.left g.right.left) (g.right.right m h.left h.right.left)

/-- A bound on the exponents whose power is one improves by one when the bound itself is not such
an exponent. -/
theorem order_bound_succ {n : Nat}
    (h : ∀ m, Nat.lt Nat.zero m → r.eqv (r.powNat x m) r.one → Nat.le n m)
    (hn : Not (r.eqv (r.powNat x n) r.one)) :
    ∀ m, Nat.lt Nat.zero m → r.eqv (r.powNat x m) r.one → Nat.le n.succ m :=
  fun m hm hx => Arithmetic.lt_of_le_of_ne (h m hm hx)
    (fun e => hn (Eq.subst (motive := fun t => r.eqv (r.powNat x t) r.one) e.symm hx))

/-- Powers respect the relation of the ring. -/
theorem Laws.powNat_congr (law : r.Laws) {y : A} (h : r.eqv x y) (n : Nat) :
    r.eqv (r.powNat x n) (r.powNat y n) :=
  Nat.rec (motive := fun n => r.eqv (r.powNat x n) (r.powNat y n)) (law.refl r.one)
    (fun _ ih => law.mul_congr h ih) n

/-- The order depends only on the value of the element. -/
theorem HasOrder.congr (law : r.Laws) {y : A} {n : Nat} (e : r.eqv x y) (h : r.HasOrder x n) :
    r.HasOrder y n :=
  And.intro h.left (And.intro
    (law.trans (law.powNat_congr (law.symm e) n) h.right.left)
    (fun m hm hy => h.right.right m hm (law.trans (law.powNat_congr e m) hy)))

end Omega.CommRingOps
