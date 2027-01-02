/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.Recursive.Pairing
public import OmegaMath.Data.Ratio

/-!
Omega original.

The primitive recursive functions and the total recursive functions of one natural number, where
a pair of arguments is passed as one number. Both are classes of functions closed under pairing,
composition and recursion, and later results are stated for every class with these properties.
Functions are compared by their values, so membership may be checked on any function with the same
values. `ManyVariables` proves that the usual definition by functions of several variables gives the
same two classes.
-/

noncomputable section

@[expose] public section

namespace Omega.Computability

open Omega Pairing

/-- Recursion on the second component of a pair: the value at `(a, 0)` is `f a`, and the value at
`(a, k + 1)` is `g` of `a`, `k` and the value at `(a, k)`. -/
def recursion (f g : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (f (left n)) (fun k y => g (pair (left n) (pair k y))) (right n)

/-- The primitive recursive functions: zero, successor and the two components of a pair, closed
under pairing, composition and recursion, and under passing to a function with the same values. -/
inductive PrimitiveRecursive : (Nat → Nat) → Prop where
  | zero : PrimitiveRecursive (fun _ => Nat.zero)
  | succ : PrimitiveRecursive Nat.succ
  | left : PrimitiveRecursive left
  | right : PrimitiveRecursive right
  | pair {f g : Nat → Nat} : PrimitiveRecursive f → PrimitiveRecursive g →
      PrimitiveRecursive (fun n => pair (f n) (g n))
  | comp {f g : Nat → Nat} : PrimitiveRecursive f → PrimitiveRecursive g →
      PrimitiveRecursive (fun n => f (g n))
  | recursion {f g : Nat → Nat} : PrimitiveRecursive f → PrimitiveRecursive g →
      PrimitiveRecursive (recursion f g)
  | congr {f g : Nat → Nat} : PrimitiveRecursive f → (∀ n, Eq (f n) (g n)) → PrimitiveRecursive g

/-- The value `m` is the least zero of `p`. -/
def IsLeastZero (p : Nat → Nat) (m : Nat) : Prop :=
  And (Eq (p m) Nat.zero) (∀ k, Nat.lt k m → Not (Eq (p k) Nat.zero))

/-- The total recursive functions: the same rules as for the primitive recursive functions, and
minimization. If for every `a` the number `m a` is the least `y` with `g (a, y) = 0`, then `m` is
recursive when `g` is. -/
inductive Recursive : (Nat → Nat) → Prop where
  | zero : Recursive (fun _ => Nat.zero)
  | succ : Recursive Nat.succ
  | left : Recursive left
  | right : Recursive right
  | pair {f g : Nat → Nat} : Recursive f → Recursive g → Recursive (fun n => pair (f n) (g n))
  | comp {f g : Nat → Nat} : Recursive f → Recursive g → Recursive (fun n => f (g n))
  | recursion {f g : Nat → Nat} : Recursive f → Recursive g → Recursive (recursion f g)
  | congr {f g : Nat → Nat} : Recursive f → (∀ n, Eq (f n) (g n)) → Recursive g
  | minimize {g m : Nat → Nat} : Recursive g →
      (∀ a, IsLeastZero (fun y => g (pair a y)) (m a)) → Recursive m

/-- The closure properties used for effective machines: the class contains zero, successor and the
components of a pair, is closed under pairing, composition and recursion, and depends only on the
values of a function. -/
structure RecursionClosed (C : (Nat → Nat) → Prop) : Prop where
  protected zero : C (fun _ => Nat.zero)
  protected succ : C Nat.succ
  protected left : C left
  protected right : C right
  protected pair : ∀ {f g : Nat → Nat}, C f → C g → C (fun n => pair (f n) (g n))
  protected comp : ∀ {f g : Nat → Nat}, C f → C g → C (fun n => f (g n))
  protected recursion : ∀ {f g : Nat → Nat}, C f → C g → C (recursion f g)
  protected congr : ∀ {f g : Nat → Nat}, C f → (∀ n, Eq (f n) (g n)) → C g

/-- The primitive recursive functions have all closure properties. -/
theorem primitiveRecursive_closed : RecursionClosed PrimitiveRecursive :=
  ⟨.zero, .succ, .left, .right, .pair, .comp, .recursion, .congr⟩

/-- The total recursive functions have all closure properties. -/
theorem recursive_closed : RecursionClosed Recursive :=
  ⟨.zero, .succ, .left, .right, .pair, .comp, .recursion, .congr⟩

/-- **The least closed class.** Every class with the closure properties contains all primitive
recursive functions. -/
theorem RecursionClosed.contains {C : (Nat → Nat) → Prop} (h : RecursionClosed C) {f : Nat → Nat}
    (hf : PrimitiveRecursive f) : C f :=
  PrimitiveRecursive.rec (motive := fun f _ => C f) h.zero h.succ h.left h.right
    (fun _ _ => h.pair) (fun _ _ => h.comp) (fun _ _ => h.recursion) (fun _ e ih => h.congr ih e) hf

/-- **Every primitive recursive function is total recursive.** -/
theorem recursive_of_primitiveRecursive {f : Nat → Nat} (h : PrimitiveRecursive f) : Recursive f :=
  recursive_closed.contains h

/-- The primitive recursive functions are exactly the functions that belong to every class with the
closure properties. -/
theorem primitiveRecursive_iff (f : Nat → Nat) : Iff (PrimitiveRecursive f)
    (∀ C : (Nat → Nat) → Prop, RecursionClosed C → C f) :=
  Iff.intro (fun h _ hC => hC.contains h) (fun h => h _ primitiveRecursive_closed)

/-- The functions that belong to two closed classes form a closed class. -/
theorem RecursionClosed.and {C D : (Nat → Nat) → Prop} (h : RecursionClosed C)
    (g : RecursionClosed D) : RecursionClosed (fun f => And (C f) (D f)) :=
  ⟨⟨h.zero, g.zero⟩, ⟨h.succ, g.succ⟩, ⟨h.left, g.left⟩, ⟨h.right, g.right⟩,
    fun a b => ⟨h.pair a.left b.left, g.pair a.right b.right⟩,
    fun a b => ⟨h.comp a.left b.left, g.comp a.right b.right⟩,
    fun a b => ⟨h.recursion a.left b.left, g.recursion a.right b.right⟩,
    fun a e => ⟨h.congr a.left e, g.congr a.right e⟩⟩

/-- All functions together form a closed class. Statements about closed classes therefore contain
the statements without any restriction on the functions. -/
theorem recursionClosed_all : RecursionClosed (fun _ => True) :=
  ⟨.intro, .intro, .intro, .intro, fun _ _ => .intro, fun _ _ => .intro, fun _ _ => .intro,
    fun _ _ => .intro⟩

/-- The least zero is determined by the function. -/
theorem IsLeastZero.unique {p : Nat → Nat} {m n : Nat} (hm : IsLeastZero p m)
    (hn : IsLeastZero p n) : Eq m n :=
  Nat.le_antisymm
    ((Nat.lt_or_ge n m).elim (fun l => False.elim (hm.right n l hn.left)) (fun l => l))
    ((Nat.lt_or_ge m n).elim (fun l => False.elim (hn.right m l hm.left)) (fun l => l))

/-- Functions with the same values have the same least zero. -/
theorem IsLeastZero.congr {p q : Nat → Nat} {m : Nat} (hm : IsLeastZero p m)
    (e : ∀ y, Eq (q y) (p y)) : IsLeastZero q m :=
  And.intro ((e m).trans hm.left) (fun k l z => hm.right k l ((e k).symm.trans z))

/-- The further closure property used for searches: the class is closed under recursion, and with a
function of two arguments that has a zero in the second one for every first one it contains the
least such zero as a function of the first one. -/
structure SearchClosed (C : (Nat → Nat) → Prop) : Prop where
  closed : RecursionClosed C
  minimize : ∀ {g m : Nat → Nat}, C g → (∀ a, IsLeastZero (fun y => g (pair a y)) (m a)) → C m

/-- The total recursive functions are closed under search. -/
theorem recursive_searchClosed : SearchClosed Recursive := ⟨recursive_closed, .minimize⟩

/-- **The least class closed under search.** Every class that is closed under recursion and search
contains all total recursive functions. -/
theorem SearchClosed.contains {C : (Nat → Nat) → Prop} (h : SearchClosed C) {f : Nat → Nat}
    (hf : Recursive f) : C f :=
  have k := h.closed
  Recursive.rec (motive := fun f _ => C f) k.zero k.succ k.left k.right
    (fun _ _ => k.pair) (fun _ _ => k.comp) (fun _ _ => k.recursion) (fun _ e ih => k.congr ih e)
    (fun _ hm ih => h.minimize ih hm) hf

/-- The total recursive functions are exactly the functions that belong to every class closed under
recursion and search. -/
theorem recursive_iff (f : Nat → Nat) : Iff (Recursive f)
    (∀ C : (Nat → Nat) → Prop, SearchClosed C → C f) :=
  Iff.intro (fun h _ hC => hC.contains h) (fun h => h _ recursive_searchClosed)

namespace RecursionClosed

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
include h

/-- The identity belongs to every closed class. -/
protected theorem id : C (fun n => n) := h.congr (h.pair h.left h.right) pair_unpair

/-- Every constant function belongs to every closed class. -/
protected theorem const (c : Nat) : C (fun _ => c) :=
  Nat.rec (motive := fun c => C (fun _ => c)) h.zero (fun _ ih => h.comp h.succ ih) c

/-- **Recursion with a parameter.** If `a`, `s` and `n` belong to the class, so does the function
whose value at `x` starts with `a x` and applies `s (x, (k, ·))` for `k = 0, …, n x - 1`. -/
theorem iterate {a s n : Nat → Nat} (ha : C a) (hs : C s) (hn : C n) :
    C (fun x => Nat.rec (motive := fun _ => Nat) (a x) (fun k y => s (pair x (pair k y))) (n x)) :=
  h.congr (h.comp (h.recursion ha hs) (h.pair h.id hn)) (fun x =>
    (congrArg (fun u => Nat.rec (motive := fun _ => Nat) (a u)
      (fun k y => s (pair u (pair k y))) (right (pair x (n x)))) (left_pair x (n x))).trans
      (congrArg (fun m => Nat.rec (motive := fun _ => Nat) (a x)
        (fun k y => s (pair x (pair k y))) m) (right_pair x (n x))))

/-- **Case distinction.** If `a`, `s` and `n` belong to the class, so does the function with the
value `a x` where `n x = 0` and `s (x, k)` where `n x = k + 1`. -/
theorem cases {a s n : Nat → Nat} (ha : C a) (hs : C s) (hn : C n) :
    C (fun x => Nat.rec (motive := fun _ => Nat) (a x) (fun k _ => s (pair x k)) (n x)) :=
  h.congr (h.iterate ha (h.comp hs (h.pair h.left (h.comp h.left h.right))) hn) (fun x =>
    Nat.rec (motive := fun m => Eq
        (Nat.rec (motive := fun _ => Nat) (a x) (fun k y =>
          s (pair (left (pair x (pair k y))) (left (right (pair x (pair k y)))))) m)
        (Nat.rec (motive := fun _ => Nat) (a x) (fun k _ => s (pair x k)) m)) rfl
      (fun k _ =>
        let y := Nat.rec (motive := fun _ => Nat) (a x) (fun k y =>
          s (pair (left (pair x (pair k y))) (left (right (pair x (pair k y)))))) k
        congrArg s (Eq.map₂ pair (left_pair x (pair k y))
          ((congrArg left (right_pair x (pair k y))).trans (left_pair k y)))) (n x))

end RecursionClosed

end Omega.Computability
