/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Algebra.QuadraticExt.Operations
public import OmegaMath.Data.FiniteRatio.Order

/-!
Omega original.

The discriminant of a quadratic algebra, and the criterion that decides when the algebra with
rational coefficients is a field.
-/

noncomputable section

@[expose] public section

namespace Omega.QuadPoly

open Omega.Polynomial

section Ring

variable {A : Type} {rel : A → A → Prop} {b c : A} (r : CommRingOps A rel)

/-- The discriminant `b² + 4c` of the relation `t² = bt + c`. -/
def discriminant (b c : A) : A := r.add (r.square b) (r.mul (r.square r.two) c)

/-- Four times the norm of `p + qt` is `(2p + bq)² - (b² + 4c)q²`, where `2p + bq` is the trace,
over every commutative ring. -/
theorem four_mul_norm (law : r.Laws) (z : QuadPoly A b c) :
    r.eqv (r.mul (r.square r.two) (norm r z))
      (r.sub (r.square (trace r z)) (r.mul (discriminant r b c) (r.square z.linear))) :=
  prove r law (.cons b (.cons c (.cons z.scalar (.cons z.linear (Variables.nil r)))))
    (Expr.two.square.mul ((e2.square.add (e0.mul (e2.mul e3))).sub (e1.mul e3.square)))
    (((e2.add e2).add (e0.mul e3)).square.sub
      ((e0.square.add (Expr.two.square.mul e1)).mul e3.square)) rfl

end Ring

section Rational

open FiniteRatio

variable {b c : FiniteRatio}

private theorem law : rationalRing.Laws := rationalRingLaws

private theorem one_ne_zero : Not (FiniteRatio.one.Equivalent FiniteRatio.zero) :=
  ne_zero_of_pos zero_lt_one

private theorem four_ne_zero :
    Not (rationalRing.square rationalRing.two |>.Equivalent FiniteRatio.zero) :=
  have two_ne : Not (rationalRing.two.Equivalent FiniteRatio.zero) :=
    ne_zero_of_pos (add_lt_add_of_lt_of_le zero_lt_one zero_le_one)
  fun e => (mul_eq_zero_iff.mp e).elim two_ne two_ne

/-- A rational square root `s` of the discriminant gives the nonzero element `(s - b)/2 + t` of
norm zero. -/
theorem norm_zero_of_square (s : FiniteRatio)
    (h : s.square.Equivalent (discriminant rationalRing b c)) :
    And (Not (Equivalent rationalRing (pair (b := b) (c := c) (s.sub b).half FiniteRatio.one)
        (zero rationalRing)))
      ((norm rationalRing (pair (b := b) (c := c) (s.sub b).half FiniteRatio.one)).Equivalent
        FiniteRatio.zero) :=
  let p := (s.sub b).half
  let z : QuadPoly FiniteRatio b c := pair p FiniteRatio.one
  have hp : (rationalRing.add p p).Equivalent (s.sub b) := half_add_half (s.sub b)
  have ht : (trace rationalRing z).Equivalent s :=
    law.trans (law.add_congr hp (law.mul_one b)) (sub_add_cancel s b)
  have vanish : (rationalRing.mul (rationalRing.square rationalRing.two)
      (norm rationalRing z)).Equivalent FiniteRatio.zero :=
    law.trans (four_mul_norm rationalRing law z)
      (law.trans (law.sub_congr (law.trans (law.mul_congr ht ht) h)
        (law.trans (law.mul_congr (law.refl (discriminant rationalRing b c))
            (law.mul_one FiniteRatio.one))
          (law.mul_one (discriminant rationalRing b c))))
        (sub_self (discriminant rationalRing b c)))
  And.intro (fun e => one_ne_zero e.right)
    ((mul_eq_zero_iff.mp vanish).elim (fun e => False.elim (four_ne_zero e)) (fun e => e))

private theorem square_of_norm_zero (z : QuadPoly FiniteRatio b c)
    (hq : Not (z.linear.Equivalent FiniteRatio.zero))
    (h : (norm rationalRing z).Equivalent FiniteRatio.zero) :
    ((trace rationalRing z).mul z.linear.inv).square.Equivalent (discriminant rationalRing b c) :=
  let t := trace rationalRing z
  let q := z.linear
  let d := discriminant rationalRing b c
  have gap : (t.square.sub (d.mul q.square)).Equivalent FiniteRatio.zero :=
    law.trans (law.symm (four_mul_norm rationalRing law z)) (mul_eq_zero_iff.mpr (Or.inr h))
  have squares : t.square.Equivalent (d.mul q.square) :=
    law.trans (law.symm (sub_add_cancel t.square (d.mul q.square)))
      (law.trans (law.add_congr gap (law.refl (d.mul q.square))) (law.zero_add _))
  have unit := mul_inv_cancel_of_ne hq
  law.trans (mul_mul_mul_comm t q.inv t q.inv)
    (law.trans (law.mul_congr squares (law.refl q.inv.square))
      (law.trans (law.mul_assoc d q.square q.inv.square)
        (law.trans (law.mul_congr (law.refl d) (law.trans (mul_mul_mul_comm q q q.inv q.inv)
          (law.trans (law.mul_congr unit unit) (law.mul_one FiniteRatio.one)))) (law.mul_one d))))

/-- In `ℚ[t]/(t² = bt + c)` every nonzero element has nonzero norm exactly when no rational number
squares to the discriminant `b² + 4c`. -/
theorem norm_ne_zero_iff_nonsquare :
    Iff (∀ z : QuadPoly FiniteRatio b c, Not (Equivalent rationalRing z (zero rationalRing)) →
        Not ((norm rationalRing z).Equivalent FiniteRatio.zero))
      (∀ s : FiniteRatio, Not (s.square.Equivalent (discriminant rationalRing b c))) :=
  Iff.intro
    (fun h s hs =>
      have isotropic := norm_zero_of_square s hs
      h _ isotropic.left isotropic.right)
    (fun h z hz hn => (equivalent_or_not z.linear FiniteRatio.zero).elim
      (fun hq =>
        have reduced : (norm rationalRing z).Equivalent z.scalar.square :=
          law.trans (norm_congr law (w := pair (b := b) (c := c) z.scalar FiniteRatio.zero)
              (And.intro (law.refl z.scalar) hq))
            (prove rationalRing law
              (.cons z.scalar (.cons b (.cons c (Variables.nil rationalRing))))
              ((e0.square.add (e1.mul (e0.mul .zero))).sub (e2.mul Expr.zero.square)) e0.square rfl)
        have hp := (mul_eq_zero_iff.mp (law.trans (law.symm reduced) hn)).elim
          (fun e => e) (fun e => e)
        hz (And.intro hp hq))
      (fun hq => h _ (square_of_norm_zero z hq hn)))

/-- The algebra `ℚ[t]/(t² = bt + c)` is a field, in the sense that every nonzero element has a
multiplicative inverse, exactly when no rational number squares to `b² + 4c`. -/
theorem exists_inverse_iff_nonsquare :
    Iff (∀ z : QuadPoly FiniteRatio b c, Not (Equivalent rationalRing z (zero rationalRing)) →
        Exists fun w : QuadPoly FiniteRatio b c =>
          Equivalent rationalRing (mul rationalRing z w) (one rationalRing))
      (∀ s : FiniteRatio, Not (s.square.Equivalent (discriminant rationalRing b c))) :=
  Iff.intro
    (fun h => norm_ne_zero_iff_nonsquare.mp (fun z hz hn => (h z hz).elim (fun w hw =>
      one_ne_zero (law.trans (law.symm (law.trans (norm_congr law hw) (norm_one law)))
        (law.trans (norm_mul law z w) (mul_eq_zero_iff.mpr (Or.inl hn)))))))
    (fun h z hz => Exists.intro (scale rationalRing (norm rationalRing z).inv (conj rationalRing z))
      (mul_scale_conj_eq_one law z (norm rationalRing z).inv
        (mul_inv_cancel_of_ne (norm_ne_zero_iff_nonsquare.mpr h z hz))))

end Rational

end Omega.QuadPoly
