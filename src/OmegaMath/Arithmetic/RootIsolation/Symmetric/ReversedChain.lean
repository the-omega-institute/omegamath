/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Interlacing

/-!
Omega original.

A chain `p (k + 1) = (X - a k) p k - b k p (k - 1)` can be read from the other end. The last member
of the chain with the coefficients in reverse order is the last member of the chain itself, and the
member before it is the last member of the chain that leaves out `a 0` and `b 0`. So for positive
`b k` the roots of these two polynomials separate each other.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open CoeffList (Same C linear)
open FiniteRatio (Lt zero)
open Polynomial (prove e0 e1 e2 e3 e4 e5 e6 e7)

/-- The polynomial `(X - c) p - d q` depends only on the polynomials `p` and `q`. -/
theorem recurrence_congr (c d : FiniteRatio) {q q' p p' : List FiniteRatio}
    (hq : Same ratios q q') (hp : Same ratios p p') :
    Same ratios (recurrence c d q p) (recurrence c d q' p') :=
  let P := polynomialsLaws
  P.sub_congr (P.mul_congr (P.refl _) hp) (P.mul_congr (P.refl _) hq)

/-- **Expansion at the first coefficient.** The member with the index `n + 1` of a chain is
`(X - a 0) q - b 1 r`, where `q` and `r` are the members of the chains that leave out one and two
coefficients at the beginning. -/
theorem chain_succ_first (a b : Nat → FiniteRatio) (n : Nat) : Same ratios (chain a b n.succ)
    (recurrence (a Nat.zero) (b Nat.zero.succ)
      (chainBefore (fun k => a k.succ.succ) (fun k => b k.succ.succ) n)
      (chain (fun k => a k.succ) (fun k => b k.succ) n)) :=
  let P := polynomialsLaws
  let a₁ := fun k : Nat => a k.succ
  let b₁ := fun k : Nat => b k.succ
  let a₂ := fun k : Nat => a k.succ.succ
  let b₂ := fun k : Nat => b k.succ.succ
  let first := recurrence (a Nat.zero) (b Nat.zero.succ)
  let Good := fun n : Nat => Same ratios (chain a b n.succ)
    (first (chainBefore a₂ b₂ n) (chain a₁ b₁ n))
  have empty : Same ratios List.nil polynomials.zero := P.symm (CoeffList.C_zero ratiosLaws)
  have plain : ∀ c d : FiniteRatio, Same ratios (recurrence c d List.nil polynomials.one)
      (linear rationalRing c) := fun c d =>
    P.trans (P.sub_congr (P.refl _) (P.mul_congr (P.refl _) empty))
      (prove polynomials P (.cons (linear rationalRing c) (.cons (C d) (.nil polynomials)))
        ((e0.mul .one).sub (e1.mul .zero)) e0 rfl)
  have two : Good Nat.zero.succ :=
    have one := P.refl polynomials.one
    P.trans (recurrence_congr (a Nat.zero.succ) (b Nat.zero.succ) one
        (plain (a Nat.zero) (b Nat.zero)))
      (P.trans (P.sub_congr (P.mul_comm _ _) (P.refl _)) (P.symm (recurrence_congr (a Nat.zero)
        (b Nat.zero.succ) one (plain (a Nat.zero.succ) (b Nat.zero.succ)))))
  have both : ∀ n, And (Good n) (Good n.succ) := fun n =>
    Nat.rec (motive := fun n => And (Good n) (Good n.succ))
      (And.intro (P.trans (plain (a Nat.zero) (b Nat.zero))
        (P.symm (plain (a Nat.zero) (b Nat.zero.succ)))) two)
      (fun n ih => And.intro ih.right (P.trans
        (recurrence_congr (a n.succ.succ) (b n.succ.succ) ih.left ih.right)
        (prove polynomials P (.cons (linear rationalRing (a n.succ.succ))
            (.cons (linear rationalRing (a Nat.zero)) (.cons (C (b Nat.zero.succ))
              (.cons (C (b n.succ.succ)) (.cons (chain a₁ b₁ n.succ) (.cons (chain a₁ b₁ n)
                (.cons (chain a₂ b₂ n) (.cons (chainBefore a₂ b₂ n) (.nil polynomials)))))))))
          ((e0.mul ((e1.mul e4).sub (e2.mul e6))).sub
            (e3.mul ((e1.mul e5).sub (e2.mul e7))))
          ((e1.mul ((e0.mul e4).sub (e3.mul e5))).sub
            (e2.mul ((e0.mul e6).sub (e3.mul e7)))) rfl))) n
  (both n).left

/-- **Reversal.** If the coefficients `a'` and `b'` are `a` and `b` in reverse order, then the two
chains have the same member with the index `n`. The member before it in the reversed chain is the
member with the index `n - 1` of the chain that leaves out the first coefficients. -/
theorem chain_reverse (n : Nat) : ∀ a b a' b' : Nat → FiniteRatio,
    (∀ i j : Nat, Eq (i.succ.add j) n → Eq (a' i) (a j)) →
    (∀ i j : Nat, Eq (i.add j.succ) n → Eq (b' i) (b j.succ)) →
    And (Same ratios (chain a' b' n) (chain a b n))
      (Same ratios (chainBefore a' b' n)
        (chainBefore (fun k => a k.succ) (fun k => b k.succ) n)) :=
  let P := polynomialsLaws
  Nat.rec (motive := fun n => ∀ a b a' b' : Nat → FiniteRatio,
      (∀ i j : Nat, Eq (i.succ.add j) n → Eq (a' i) (a j)) →
      (∀ i j : Nat, Eq (i.add j.succ) n → Eq (b' i) (b j.succ)) →
      And (Same ratios (chain a' b' n) (chain a b n))
        (Same ratios (chainBefore a' b' n)
          (chainBefore (fun k => a k.succ) (fun k => b k.succ) n)))
    (fun _ _ _ _ _ _ => And.intro (P.refl _) (P.refl _))
    (fun n ih a b a' b' ha hb =>
      have h := ih (fun k => a k.succ) (fun k => b k.succ) a' b'
        (fun i j e => ha i j.succ (congrArg Nat.succ e))
        (fun i j e => hb i j.succ (congrArg Nat.succ e))
      And.intro (P.trans (Eq.subst (motive := fun c => Same ratios (chain a' b' n.succ)
          (recurrence c (b Nat.zero.succ)
            (chainBefore (fun k => a k.succ.succ) (fun k => b k.succ.succ) n)
            (chain (fun k => a k.succ) (fun k => b k.succ) n))) (ha n Nat.zero rfl)
        (Eq.subst (motive := fun d => Same ratios (chain a' b' n.succ) (recurrence (a' n) d
            (chainBefore (fun k => a k.succ.succ) (fun k => b k.succ.succ) n)
            (chain (fun k => a k.succ) (fun k => b k.succ) n))) (hb n Nat.zero rfl)
          (recurrence_congr (a' n) (b' n) h.right h.left)))
        (P.symm (chain_succ_first a b n))) h.left) n

/-- **The roots of the last member and of the shortened chain separate each other.** For positive
`b 1, ..., b n` the real roots of the member with the index `n + 1` of a chain and the real roots of
the member with the index `n` of the chain that leaves out `a 0` and `b 0` alternate strictly. -/
theorem interlaces_realRoots_shortened {a b : Nat → FiniteRatio} {n : Nat}
    (h : ∀ k, Nat.lt Nat.zero k → Nat.lt k n.succ → Lt zero (b k)) {p q : List FiniteRatio}
    (hp : Not (Same ratios p List.nil)) (ep : Same ratios p (chain a b n.succ))
    (hq : Not (Same ratios q List.nil))
    (eq : Same ratios q (chain (fun k => a k.succ) (fun k => b k.succ) n)) :
    Interlaces (List.map (realRoot p) (realRoots p hp))
      (List.map (realRoot q) (realRoots q hq)) :=
  let P := polynomialsLaws
  let a' := fun i => a (Nat.sub n i)
  let b' := fun i => b (Nat.sub n.succ i)
  have back : ∀ i j m : Nat, Eq (i.add j) m → Eq (Nat.sub m i) j := fun i j _ e =>
    Eq.subst (motive := fun m => Eq (Nat.sub m i) j) e (Nat.add_sub_cancel_left i j)
  have reversed := chain_reverse n.succ a b a' b'
    (fun i j e => congrArg a (back i j n (Nat.succ.inj ((Nat.succ_add i j).symm.trans e))))
    (fun i j e => congrArg b (back i j.succ n.succ e))
  interlaces_realRoots_chain (a := a') (b := b')
    (fun k pos less => h (Nat.sub n.succ k) (Nat.sub_pos_of_lt less)
      (Nat.sub_lt (Nat.succ_pos n) pos))
    hq (P.trans eq (P.symm reversed.right)) hp (P.trans ep (P.symm reversed.left))

end Omega.RatioPolynomial
