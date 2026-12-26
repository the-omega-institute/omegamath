/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Quaternion.OverRing
public import OmegaMath.Harmonic.ChebyshevHecke.Recurrence

/-!
Omega original.

The reflection recurrence `xₙ₊₂ = xₙ₊₁ xₙ* xₙ₊₁` on quaternions of norm one over a commutative
ring, and its closed form through Chebyshev polynomials of the inner product of the first two
terms.
-/

noncomputable section

@[expose] public section

namespace Omega.Chebyshev

open RingQuaternion Polynomial

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- The recurrence `xₙ₊₂ = xₙ₊₁ xₙ* xₙ₊₁`. -/
def ReflectionRecurrence (x : Nat → RingQuaternion A) : Prop :=
  ∀ n : Nat, RingQuaternion.Equiv r (x n.succ.succ)
    (RingQuaternion.mul r (RingQuaternion.mul r (x n.succ) (RingQuaternion.conj r (x n)))
      (x n.succ))

/-- The closed form `xₙ₊₁ = Uₙ(c) x₁ - Uₙ₋₁(c) x₀`, where `Uₙ₋₁` is written `V n` so that
`U₋₁ = 0`. -/
def ChebyshevForm (x : Nat → RingQuaternion A) (c : A) : Prop :=
  ∀ n : Nat, RingQuaternion.Equiv r (x n.succ)
    (combine r (U r c n) (x (.succ .zero)) (V r c n) (x .zero))

variable {r} (law : r.Laws)
include law

/-- Consecutive terms with inner product `c` and unit norms satisfy the linear recurrence
`xₙ₊₂ = 2 c xₙ₊₁ - xₙ` exactly when they satisfy the reflection recurrence. -/
private theorem linear_reflection (a b : RingQuaternion A) (c : A)
    (hb : r.eqv (normSq r b) r.one) (hc : r.eqv (RingQuaternion.dot r a b) c) :
    RingQuaternion.Equiv r (RingQuaternion.mul r (RingQuaternion.mul r b (conj r a)) b)
      (combine r (r.mul r.two c) b r.one a) :=
  RingQuaternion.Equiv.trans law (reflection law b a)
    (combine_congr law
      (law.mul_congr (law.refl r.two) (law.trans (RingQuaternion.dot_comm law b a) hc))
      (RingQuaternion.Equiv.refl law b) hb (RingQuaternion.Equiv.refl law a))

/-- One step of the linear recurrence preserves unit norms and the consecutive inner product. -/
private theorem linear_invariants (a b : RingQuaternion A) (c : A)
    (ha : r.eqv (normSq r a) r.one) (hb : r.eqv (normSq r b) r.one)
    (hc : r.eqv (RingQuaternion.dot r a b) c) :
    let d := combine r (r.mul r.two c) b r.one a
    And (r.eqv (normSq r d) r.one) (r.eqv (RingQuaternion.dot r b d) c) :=
  let k := r.mul r.two c
  let d := combine r k b r.one a
  have hbd : r.eqv (RingQuaternion.dot r b d) c :=
    law.trans (dot_combine law k r.one b a b)
      (law.trans (law.sub_congr (law.mul_congr (law.refl k) hb)
        (law.mul_congr (law.refl r.one) (law.trans (RingQuaternion.dot_comm law b a) hc)))
        (prove r law (.cons c (Variables.nil r))
          (((Expr.two.mul e0).mul .one).sub (Expr.one.mul e0)) e0 rfl))
  have had : r.eqv (RingQuaternion.dot r a d) (r.sub (r.mul k c) r.one) :=
    law.trans (dot_combine law k r.one b a a)
      (law.sub_congr (law.mul_congr (law.refl k) hc)
        (law.trans (law.mul_congr (law.refl r.one) ha) (law.mul_one r.one)))
  And.intro
    (law.trans (dot_combine law k r.one b a d)
      (law.trans (law.sub_congr
          (law.mul_congr (law.refl k) (law.trans (RingQuaternion.dot_comm law d b) hbd))
          (law.mul_congr (law.refl r.one) (law.trans (RingQuaternion.dot_comm law d a) had)))
        (prove r law (.cons c (Variables.nil r))
          (((Expr.two.mul e0).mul e0).sub (Expr.one.mul (((Expr.two.mul e0).mul e0).sub .one)))
          .one rfl)))
    hbd

/-- Unit norms and a constant consecutive inner product propagate along the linear recurrence. -/
private theorem invariants (x : Nat → RingQuaternion A) (c : A)
    (h0 : r.eqv (normSq r (x .zero)) r.one) (h1 : r.eqv (normSq r (x (.succ .zero))) r.one)
    (hc : r.eqv (RingQuaternion.dot r (x .zero) (x (.succ .zero))) c)
    (step : ∀ n : Nat, r.eqv (normSq r (x n)) r.one → r.eqv (normSq r (x n.succ)) r.one →
      r.eqv (RingQuaternion.dot r (x n) (x n.succ)) c →
      RingQuaternion.Equiv r (x n.succ.succ) (combine r (r.mul r.two c) (x n.succ) r.one (x n)))
    (n : Nat) :
    And (r.eqv (normSq r (x n)) r.one) (And (r.eqv (normSq r (x n.succ)) r.one)
      (r.eqv (RingQuaternion.dot r (x n) (x n.succ)) c)) :=
  Nat.rec (motive := fun n => And (r.eqv (normSq r (x n)) r.one)
      (And (r.eqv (normSq r (x n.succ)) r.one)
        (r.eqv (RingQuaternion.dot r (x n) (x n.succ)) c)))
    (And.intro h0 (And.intro h1 hc))
    (fun n ih =>
      have s := step n ih.left ih.right.left ih.right.right
      have next := linear_invariants law (x n) (x n.succ) c ih.left ih.right.left ih.right.right
      And.intro ih.right.left (And.intro (law.trans (dot_congr law s s) next.left)
        (law.trans (dot_congr law (RingQuaternion.Equiv.refl law (x n.succ)) s) next.right))) n

private theorem combine_step (a b : RingQuaternion A) (c u v u' : A) :
    RingQuaternion.Equiv r
      (combine r (r.mul r.two c) (combine r u b v a) r.one (combine r u' b (r.sub
        (r.mul (r.mul r.two c) v) u) a))
      (combine r (r.sub (r.mul (r.mul r.two c) u) u') b u a) :=
  let entry := fun (s t : A) =>
    (prove r law (.cons c (.cons u (.cons v (.cons u' (.cons s (.cons t (Variables.nil r)))))))
      (((Expr.two.mul e0).mul ((e1.mul e5).sub (e2.mul e4))).sub
        (Expr.one.mul ((e3.mul e5).sub ((((Expr.two.mul e0).mul e2).sub e1).mul e4))))
      (((((Expr.two.mul e0).mul e1).sub e3).mul e5).sub (e1.mul e4)) rfl
      : r.eqv (r.sub (r.mul (r.mul r.two c) (r.sub (r.mul u t) (r.mul v s)))
          (r.mul r.one (r.sub (r.mul u' t)
            (r.mul (r.sub (r.mul (r.mul r.two c) v) u) s))))
        (r.sub (r.mul (r.sub (r.mul (r.mul r.two c) u) u') t) (r.mul u s)))
  And.intro (entry a.w b.w) (And.intro (entry a.x b.x)
    (And.intro (entry a.y b.y) (entry a.z b.z)))

/-- The linear combinations `Uₙ(c) b - Uₙ₋₁(c) a` satisfy the three-term recurrence. -/
private theorem form_step (a b : RingQuaternion A) (c : A) (n : Nat) :
    RingQuaternion.Equiv r
      (combine r (U r c n.succ) b (V r c n.succ) a)
      (combine r (r.mul r.two c) (combine r (U r c n) b (V r c n) a) r.one
        (combine r (V r c n) b (r.sub (r.mul (r.mul r.two c) (V r c n)) (U r c n)) a)) :=
  RingQuaternion.Equiv.symm law (RingQuaternion.Equiv.trans law
    (combine_step law a b c (U r c n) (V r c n) (V r c n))
    (combine_congr law (law.symm (V_step r law c n)) (RingQuaternion.Equiv.refl law b)
      (law.refl (U r c n)) (RingQuaternion.Equiv.refl law a)))

private theorem previous_coefficient (c : A) (n : Nat) :
    r.eqv (r.sub (r.mul (r.mul r.two c) (V r c n.succ)) (U r c n.succ)) (V r c n) :=
  law.trans (law.sub_congr (law.refl (r.mul (r.mul r.two c) (V r c n.succ))) (V_step r law c n))
    (prove r law (.cons (r.mul (r.mul r.two c) (V r c n.succ)) (.cons (V r c n) (Variables.nil r)))
      (e0.sub (e0.sub e1)) e1 rfl)

private theorem first_coefficient (c : A) :
    And (r.eqv (V r c .zero) r.zero)
      (r.eqv (r.sub (r.mul (r.mul r.two c) (V r c .zero)) (U r c .zero)) (r.neg r.one)) :=
  And.intro (law.refl r.zero)
    (law.trans (law.sub_congr (law.refl (r.mul (r.mul r.two c) r.zero)) (U_zero r law c))
      (prove r law (.cons c (Variables.nil r)) (((Expr.two.mul e0).mul .zero).sub .one)
        Expr.one.neg rfl))

/-- The closed form implies the linear recurrence `xₙ₊₂ = 2 c xₙ₊₁ - xₙ`. -/
theorem linear_of_chebyshevForm (x : Nat → RingQuaternion A) (c : A)
    (h : ChebyshevForm r x c) (n : Nat) :
    RingQuaternion.Equiv r (x n.succ.succ)
      (combine r (r.mul r.two c) (x n.succ) r.one (x n)) :=
  let a := x .zero
  let b := x (.succ .zero)
  let k := r.mul r.two c
  let back := fun n : Nat =>
    combine r (V r c n) b (r.sub (r.mul k (V r c n)) (U r c n)) a
  have previous : RingQuaternion.Equiv r (back n) (x n) :=
    Nat.rec (motive := fun n => RingQuaternion.Equiv r (back n) (x n))
      (have f := first_coefficient law c
        let entry := fun s t : A =>
          (law.trans (law.sub_congr (law.mul_congr f.left (law.refl t))
            (law.mul_congr f.right (law.refl s)))
            (prove r law (.cons s (.cons t (Variables.nil r)))
              ((Expr.zero.mul e1).sub (Expr.one.neg.mul e0)) e0 rfl)
            : r.eqv (r.sub (r.mul (V r c .zero) t)
              (r.mul (r.sub (r.mul k (V r c .zero)) (U r c .zero)) s)) s)
        And.intro (entry a.w b.w) (And.intro (entry a.x b.x)
          (And.intro (entry a.y b.y) (entry a.z b.z))))
      (fun n _ => RingQuaternion.Equiv.trans law
        (combine_congr law (law.refl (U r c n)) (RingQuaternion.Equiv.refl law b)
          (previous_coefficient law c n) (RingQuaternion.Equiv.refl law a))
        (RingQuaternion.Equiv.symm law (h n))) n
  RingQuaternion.Equiv.trans law (h n.succ) (RingQuaternion.Equiv.trans law (form_step law a b c n)
    (combine_congr law (law.refl k) (RingQuaternion.Equiv.symm law (h n)) (law.refl r.one)
      previous))

/-- The linear recurrence implies the closed form. -/
theorem chebyshevForm_of_linear (x : Nat → RingQuaternion A) (c : A)
    (h : ∀ n : Nat, RingQuaternion.Equiv r (x n.succ.succ)
      (combine r (r.mul r.two c) (x n.succ) r.one (x n))) : ChebyshevForm r x c :=
  let a := x .zero
  let b := x (.succ .zero)
  let k := r.mul r.two c
  let form := fun n : Nat => combine r (U r c n) b (V r c n) a
  have base : RingQuaternion.Equiv r b (form .zero) :=
    let entry := fun s t : A =>
      (law.symm (law.trans (law.sub_congr (law.mul_congr (U_zero r law c) (law.refl t))
        (law.refl (r.mul r.zero s)))
        (prove r law (.cons s (.cons t (Variables.nil r)))
          ((Expr.one.mul e1).sub (Expr.zero.mul e0)) e1 rfl))
        : r.eqv t (r.sub (r.mul (U r c .zero) t) (r.mul (V r c .zero) s)))
    And.intro (entry a.w b.w) (And.intro (entry a.x b.x)
      (And.intro (entry a.y b.y) (entry a.z b.z)))
  have next : RingQuaternion.Equiv r (x (.succ (.succ .zero))) (form (.succ .zero)) :=
    let entry := fun s t : A =>
      (law.symm (law.sub_congr (law.mul_congr (U_one r law c) (law.refl t))
        (law.mul_congr (V_one r law c) (law.refl s)))
        : r.eqv (r.sub (r.mul k t) (r.mul r.one s))
          (r.sub (r.mul (U r c (.succ .zero)) t) (r.mul (V r c (.succ .zero)) s)))
    RingQuaternion.Equiv.trans law (h .zero)
      (And.intro (entry a.w b.w) (And.intro (entry a.x b.x)
        (And.intro (entry a.y b.y) (entry a.z b.z))))
  have both : ∀ n : Nat, And (RingQuaternion.Equiv r (x n.succ) (form n))
      (RingQuaternion.Equiv r (x n.succ.succ) (form n.succ)) := fun n =>
    Nat.rec (motive := fun n => And (RingQuaternion.Equiv r (x n.succ) (form n))
        (RingQuaternion.Equiv r (x n.succ.succ) (form n.succ)))
      (And.intro base next)
      (fun n ih => And.intro ih.right
        (RingQuaternion.Equiv.trans law (h n.succ) (RingQuaternion.Equiv.trans law
          (combine_congr law (law.refl k) ih.right (law.refl r.one) ih.left)
          (RingQuaternion.Equiv.symm law (RingQuaternion.Equiv.trans law
            (form_step law a b c n.succ)
            (combine_congr law (law.refl k) (RingQuaternion.Equiv.refl law (form n.succ))
              (law.refl r.one) (combine_congr law (law.refl (U r c n))
                (RingQuaternion.Equiv.refl law b) (previous_coefficient law c n)
                (RingQuaternion.Equiv.refl law a)))))))) n
  fun n => (both n).left

/-- The inner product with the first term is the Chebyshev polynomial of the first kind. -/
theorem dot_eq_T (x : Nat → RingQuaternion A) (c : A) (h0 : r.eqv (normSq r (x .zero)) r.one)
    (hc : r.eqv (RingQuaternion.dot r (x .zero) (x (.succ .zero))) c)
    (h : ChebyshevForm r x c) (n : Nat) :
    r.eqv (RingQuaternion.dot r (x .zero) (x n)) (T r c n) :=
  Nat.rec (motive := fun n => r.eqv (RingQuaternion.dot r (x .zero) (x n)) (T r c n)) h0
    (fun n _ => law.trans (dot_congr law (RingQuaternion.Equiv.refl law (x .zero)) (h n))
      (law.trans (dot_combine law (U r c n) (V r c n) (x (.succ .zero)) (x .zero) (x .zero))
        (law.trans (law.sub_congr (law.mul_congr (law.refl (U r c n)) hc)
          (law.mul_congr (law.refl (V r c n)) h0))
          (prove r law (.cons c (.cons (T r c n) (.cons (V r c n) (Variables.nil r))))
            (((e1.add (e0.mul e2)).mul e0).sub (e2.mul .one))
            ((e0.mul e1).add ((e0.square.sub .one).mul e2)) rfl)))) n

/-- For a sequence whose first two terms have unit norm, the reflection recurrence holds exactly
when the sequence has the Chebyshev closed form at the inner product of its first two terms. -/
theorem reflectionRecurrence_iff_chebyshevForm (x : Nat → RingQuaternion A)
    (h0 : r.eqv (normSq r (x .zero)) r.one)
    (h1 : r.eqv (normSq r (x (.succ .zero))) r.one) :
    Iff (ReflectionRecurrence r x)
      (ChebyshevForm r x (RingQuaternion.dot r (x .zero) (x (.succ .zero)))) :=
  let c := RingQuaternion.dot r (x .zero) (x (.succ .zero))
  Iff.intro
    (fun h =>
      let step := fun (n : Nat) (_ : r.eqv (normSq r (x n)) r.one)
          (hb : r.eqv (normSq r (x n.succ)) r.one)
          (hc : r.eqv (RingQuaternion.dot r (x n) (x n.succ)) c) =>
        RingQuaternion.Equiv.trans law (h n) (linear_reflection law (x n) (x n.succ) c hb hc)
      chebyshevForm_of_linear law x c (fun n =>
        have i := invariants law x c h0 h1 (law.refl c) step n
        step n i.left i.right.left i.right.right))
    (fun h n =>
      have linear := linear_of_chebyshevForm law x c h
      have i := invariants law x c h0 h1 (law.refl c) (fun n _ _ _ => linear n) n
      RingQuaternion.Equiv.trans law (linear n) (RingQuaternion.Equiv.symm law
        (linear_reflection law (x n) (x n.succ) c i.right.left i.right.right)))

/-- The reflection recurrence on unit quaternions is equivalent to the full Chebyshev
description: every term has unit norm, `xₙ₊₁ = Uₙ(c) x₁ - Uₙ₋₁(c) x₀`, and the inner product with
the first term is `Tₙ(c)`, where `c` is the inner product of the first two terms. -/
theorem reflection_iff_chebyshev (x : Nat → RingQuaternion A) :
    let c := RingQuaternion.dot r (x .zero) (x (.succ .zero))
    Iff
      (And (r.eqv (normSq r (x .zero)) r.one) (And (r.eqv (normSq r (x (.succ .zero))) r.one)
        (ReflectionRecurrence r x)))
      (∀ n : Nat, And (r.eqv (normSq r (x n)) r.one)
        (And (RingQuaternion.Equiv r (x n.succ)
            (combine r (U r c n) (x (.succ .zero)) (V r c n) (x .zero)))
          (r.eqv (RingQuaternion.dot r (x .zero) (x n)) (T r c n)))) :=
  let c := RingQuaternion.dot r (x .zero) (x (.succ .zero))
  Iff.intro
    (fun h =>
      have form := (reflectionRecurrence_iff_chebyshevForm law x h.left h.right.left).mp
        h.right.right
      fun n => And.intro
        (invariants law x c h.left h.right.left (law.refl c)
          (fun n _ _ _ => linear_of_chebyshevForm law x c form n) n).left
        (And.intro (form n) (dot_eq_T law x c h.left (law.refl c) form n)))
    (fun h => And.intro (h .zero).left (And.intro (h (.succ .zero)).left
      ((reflectionRecurrence_iff_chebyshevForm law x (h .zero).left (h (.succ .zero)).left).mpr
        (fun n => (h n).right.left))))

end Omega.Chebyshev
