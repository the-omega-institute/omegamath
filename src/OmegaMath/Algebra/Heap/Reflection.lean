/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Heap.Basic

/-!
Omega original.

Repeated reflection in a heap produces the powers of an anchored group, and folding a chain of
points returns its last point.
-/

noncomputable section

@[expose] public section

namespace Omega.Heap

variable {A : Type u} {relation : A → A → Prop} (H : Heap A relation)

/-- The sequence `a, b, [b, a, b], …` in which each point after the second is the reflection
`[x, y, x]` of the point `y` before last in the last point `x`. -/
def reflectionSeq (a b : A) (n : Nat) : A :=
  Nat.rec (motive := fun _ => A → A → A) (fun first _ => first)
    (fun _ tail first second => tail second (H.tri second first second)) n a b

/-- The reflection sequence starts at `a`. -/
theorem reflectionSeq_zero (a b : A) : Eq (H.reflectionSeq a b Nat.zero) a := rfl

/-- The second point of the reflection sequence is `b`. -/
theorem reflectionSeq_one (a b : A) : Eq (H.reflectionSeq a b Nat.zero.succ) b := rfl

/-- Every further point of the reflection sequence is `x(n+2) = [x(n+1), x(n), x(n+1)]`. -/
theorem reflectionSeq_succ_succ (a b : A) (n : Nat) :
    Eq (H.reflectionSeq a b n.succ.succ)
      (H.tri (H.reflectionSeq a b n.succ) (H.reflectionSeq a b n)
        (H.reflectionSeq a b n.succ)) :=
  Nat.rec (motive := fun n => ∀ a b, Eq (H.reflectionSeq a b n.succ.succ)
      (H.tri (H.reflectionSeq a b n.succ) (H.reflectionSeq a b n) (H.reflectionSeq a b n.succ)))
    (fun _ _ => rfl) (fun _ ih a b => ih b (H.tri b a b)) n a b

/-- The fold `I(0) = c`, `I(k+1) = [x(k+1), x(k), I(k)]` along the chain `x(0), …, x(n)`,
started from the value `c`. -/
def chainFold (x : Nat → A) (c : A) (n : Nat) : A :=
  Nat.rec (motive := fun _ => A) c (fun k value => H.tri (x k.succ) (x k) value) n

namespace Laws

variable {H} (law : H.Laws)
include law

/-- Reflecting the power `bⁿ` in the power `bⁿ⁺¹`, both taken in the group at `a`, gives the
power `bⁿ⁺²`. -/
theorem tri_pow (a b : A) (n : Nat) :
    H.eqv (H.tri ((H.groupAt a).pow b n.succ) ((H.groupAt a).pow b n)
      ((H.groupAt a).pow b n.succ)) ((H.groupAt a).pow b n.succ.succ) :=
  law.trans (law.tri_eq_mul_inv_mul a _ _ _) ((law.groupAt_laws a).pow_reflect b n)

/-- A sequence starts at `a`, continues with `b` and obeys `x(n+2) = [x(n+1), x(n), x(n+1)]`
exactly when its `n`-th point is the power `bⁿ` in the group at `a` for every `n`. -/
theorem reflection_iff_pow (a b : A) (x : Nat → A) :
    Iff (And (H.eqv (x Nat.zero) a) (And (H.eqv (x Nat.zero.succ) b)
        (∀ n, H.eqv (x n.succ.succ) (H.tri (x n.succ) (x n) (x n.succ)))))
      (∀ n, H.eqv (x n) ((H.groupAt a).pow b n)) :=
  let power := (H.groupAt a).pow b
  have one : H.eqv (power Nat.zero.succ) b := (law.groupAt_laws a).pow_one b
  Iff.intro
    (fun h n =>
      have both : And (H.eqv (x n) (power n)) (H.eqv (x n.succ) (power n.succ)) :=
        Nat.rec (motive := fun n => And (H.eqv (x n) (power n)) (H.eqv (x n.succ) (power n.succ)))
          (And.intro h.left (law.trans h.right.left (law.symm one)))
          (fun k ih => And.intro ih.right (law.trans (h.right.right k)
            (law.trans (law.tri_congr ih.right ih.left ih.right) (law.tri_pow a b k)))) n
      both.left)
    (fun h => And.intro (h Nat.zero) (And.intro (law.trans (h Nat.zero.succ) one)
      (fun n => law.trans (h n.succ.succ) (law.symm
        (law.trans (law.tri_congr (h n.succ) (h n) (h n.succ)) (law.tri_pow a b n))))))

/-- The `n`-th point of the reflection sequence through `a` and `b` is the power `bⁿ` in the
group at `a`. -/
theorem reflectionSeq_eq_pow (a b : A) (n : Nat) :
    H.eqv (H.reflectionSeq a b n) ((H.groupAt a).pow b n) :=
  (law.reflection_iff_pow a b (H.reflectionSeq a b)).mp
    (And.intro (law.refl a) (And.intro (law.refl b)
      (fun n => Eq.subst (motive := H.eqv (H.reflectionSeq a b n.succ.succ))
        (H.reflectionSeq_succ_succ a b n) (law.refl _)))) n

/-- The fold of a chain started from any value `c` depends only on the two ends of the chain:
it is `[x(n), x(0), c]`. -/
theorem chainFold_eq (x : Nat → A) (c : A) (n : Nat) :
    H.eqv (H.chainFold x c n) (H.tri (x n) (x Nat.zero) c) :=
  Nat.rec (motive := fun n => H.eqv (H.chainFold x c n) (H.tri (x n) (x Nat.zero) c))
    (law.symm (law.tri_self_left (x Nat.zero) c))
    (fun k ih => law.trans (law.tri_congr_right (x k.succ) (x k) ih)
      (law.trans (law.symm (law.tri_assoc (x k.succ) (x k) (x k) (x Nat.zero) c))
        (law.tri_congr_left (law.tri_self_right (x k.succ) (x k)) (x Nat.zero) c))) n

/-- The fold of a chain started from its first point is its last point. -/
theorem chainFold_eq_last (x : Nat → A) (n : Nat) :
    H.eqv (H.chainFold x (x Nat.zero) n) (x n) :=
  law.trans (law.chainFold_eq x (x Nat.zero) n) (law.tri_self_right (x n) (x Nat.zero))

/-- The fold of a chain started from its first point returns to that point exactly when the
chain is closed. -/
theorem chainFold_eq_first_iff (x : Nat → A) (n : Nat) :
    Iff (H.eqv (H.chainFold x (x Nat.zero) n) (x Nat.zero)) (H.eqv (x n) (x Nat.zero)) :=
  Iff.intro (law.trans (law.symm (law.chainFold_eq_last x n)))
    (law.trans (law.chainFold_eq_last x n))

/-- Along a closed chain the fold returns every starting value unchanged. -/
theorem chainFold_closed (x : Nat → A) (c : A) (n : Nat) (closed : H.eqv (x n) (x Nat.zero)) :
    H.eqv (H.chainFold x c n) c :=
  law.trans (law.chainFold_eq x c n)
    (law.trans (law.tri_congr_left closed (x Nat.zero) c) (law.tri_self_left (x Nat.zero) c))

end Laws
end Omega.Heap

namespace Omega.GroupOps

variable {A : Type u} {relation : A → A → Prop} (G : GroupOps A relation)

/-- The product `(x(n) x(n-1)⁻¹) ⋯ (x(1) x(0)⁻¹)` of the increments of a chain, later steps on
the left. -/
def increments (x : Nat → A) (n : Nat) : A :=
  Nat.rec (motive := fun _ => A) G.one
    (fun k product => G.mul (G.mul (x k.succ) (G.inv (x k))) product) n

/-- In any group the increments of a chain telescope to `x(n) x(0)⁻¹`. -/
theorem Laws.increments_telescope {G : GroupOps A relation} (law : G.Laws) (x : Nat → A)
    (n : Nat) : G.eqv (G.increments x n) (G.mul (x n) (G.inv (x Nat.zero))) :=
  law.trans (law.heap_laws.chainFold_eq x G.one n) (law.mul_one _)

end Omega.GroupOps
