/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaInit.Data.Nat.Basic

/-!
Omega original.

Cantor's enumeration of the pairs of natural numbers along the diagonals, given by its step, and
the number of a pair. The two maps are inverse to each other, so a pair of natural numbers is the
same as one natural number. No square root is taken: the pair with a given number is reached by
counting.
-/

noncomputable section

@[expose] public section

namespace Omega.Pairing

open Omega

/-- The pair after `(a, b)`: one step along the diagonal, and from its end `(0, b)` to the start
`(b + 1, 0)` of the next diagonal. -/
def advance (p : Prod Nat Nat) : Prod Nat Nat :=
  Nat.rec (motive := fun _ => Prod Nat Nat) (Prod.mk p.snd.succ Nat.zero)
    (fun a _ => Prod.mk a p.snd.succ) p.fst

/-- The pair with the number `n`. -/
def unpair (n : Nat) : Prod Nat Nat :=
  Nat.rec (motive := fun _ => Prod Nat Nat) (Prod.mk Nat.zero Nat.zero) (fun _ p => advance p) n

/-- The first component of the pair with the number `n`. -/
def left (n : Nat) : Nat := (unpair n).fst

/-- The second component of the pair with the number `n`. -/
def right (n : Nat) : Nat := (unpair n).snd

/-- The sum `1 + 2 + … + n`, which is the number of the first pair of the diagonal `n`. -/
def triangle (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) Nat.zero (fun k t => t.add k.succ) n

/-- The number of the pair `(a, b)`: the numbers of all earlier diagonals come first, then `b`
counts along the diagonal. -/
def pair (a b : Nat) : Nat := (triangle (a.add b)).add b

/-- On the diagonal `s` the number `triangle s + b` belongs to the pair `(a, b)` with
`a + b = s`. -/
private theorem unpair_diagonal (s : Nat) :
    ∀ b a, Eq (a.add b) s → Eq (unpair ((triangle s).add b)) (Prod.mk a b) :=
  have walk : ∀ s, Eq (unpair (triangle s)) (Prod.mk s Nat.zero) →
      ∀ b a, Eq (a.add b) s → Eq (unpair ((triangle s).add b)) (Prod.mk a b) :=
    fun s start b => Nat.rec (motive := fun b => ∀ a, Eq (a.add b) s →
        Eq (unpair ((triangle s).add b)) (Prod.mk a b))
      (fun _ e => start.trans (congrArg (fun n => Prod.mk n Nat.zero) e.symm))
      (fun b ih a e => congrArg advance (ih a.succ ((Nat.succ_add a b).trans e))) b
  Nat.rec (motive := fun s => ∀ b a, Eq (a.add b) s →
      Eq (unpair ((triangle s).add b)) (Prod.mk a b))
    (walk Nat.zero rfl)
    (fun s ih => walk s.succ (congrArg advance (ih s Nat.zero (Nat.zero_add s)))) s

/-- **Decoding a pair.** The pair with the number of `(a, b)` is `(a, b)`. -/
theorem unpair_pair (a b : Nat) : Eq (unpair (pair a b)) (Prod.mk a b) :=
  unpair_diagonal (a.add b) b a rfl

/-- The first component of the pair with the number of `(a, b)` is `a`. -/
theorem left_pair (a b : Nat) : Eq (left (pair a b)) a := congrArg Prod.fst (unpair_pair a b)

/-- The second component of the pair with the number of `(a, b)` is `b`. -/
theorem right_pair (a b : Nat) : Eq (right (pair a b)) b := congrArg Prod.snd (unpair_pair a b)

/-- The next pair has the next number. -/
private theorem pair_advance (a b : Nat) :
    Eq (pair (advance (Prod.mk a b)).fst (advance (Prod.mk a b)).snd) (pair a b).succ :=
  Nat.rec (motive := fun a => Eq (pair (advance (Prod.mk a b)).fst (advance (Prod.mk a b)).snd)
      (pair a b).succ)
    (congrArg (fun n : Nat => Nat.succ ((triangle n).add b)) (Nat.zero_add b).symm)
    (fun a _ => congrArg (fun n : Nat => Nat.succ ((triangle n).add b)) (Nat.succ_add a b).symm) a

/-- **Every number is the number of a pair**, namely of the pair it decodes to. -/
theorem pair_unpair (n : Nat) : Eq (pair (left n) (right n)) n :=
  Nat.rec (motive := fun n => Eq (pair (left n) (right n)) n) rfl
    (fun n ih => (pair_advance (left n) (right n)).trans (congrArg Nat.succ ih)) n

/-- Two pairs with the same number are equal, component by component. -/
theorem pair_inj {a b c d : Nat} (h : Eq (pair a b) (pair c d)) : And (Eq a c) (Eq b d) :=
  And.intro ((left_pair a b).symm.trans ((congrArg left h).trans (left_pair c d)))
    ((right_pair a b).symm.trans ((congrArg right h).trans (right_pair c d)))

/-- Neither component exceeds the number of the pair. -/
theorem le_pair (a b : Nat) : And (Nat.le a (pair a b)) (Nat.le b (pair a b)) :=
  have grow : ∀ n, Nat.le n (triangle n) := fun n =>
    Nat.rec (motive := fun n => Nat.le n (triangle n)) (Nat.le_refl _)
      (fun n _ => Nat.le_add_left n.succ (triangle n)) n
  And.intro
    (Nat.le_trans (Nat.le_add_right a b)
      (Nat.le_trans (grow (a.add b)) (Nat.le_add_right _ b)))
    (Nat.le_add_left b _)

/-- The components of the pair with the number `n` are at most `n`. -/
theorem components_le (n : Nat) : And (Nat.le (left n) n) (Nat.le (right n) n) :=
  Eq.subst (motive := fun m => And (Nat.le (left n) m) (Nat.le (right n) m)) (pair_unpair n)
    (le_pair (left n) (right n))

end Omega.Pairing
