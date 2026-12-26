/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Harmonic.ChebyshevHecke.Recurrence

/-!
Omega original.

Square factorizations of odd first-kind Chebyshev polynomials shifted by one, with the case of
index five.
-/

noncomputable section

@[expose] public section

namespace Omega.Chebyshev

open Omega.Polynomial

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

section
variable (law : r.Laws)
include law

private theorem T_odd (x : A) (m : Nat) :
    r.eqv (T r x (m.add m.succ))
      (r.add (r.mul (T r x m) (T r x m.succ))
        (r.mul (r.sub (r.square x) r.one) (r.mul (V r x m) (V r x m.succ)))) :=
  (add_indices r law x m m.succ).left

/-- Over every commutative ring `T₂ₘ₊₁(x) + 1 = (x + 1)(Uₘ(x) - Uₘ₋₁(x))²`, where
`V` lists the second-kind values shifted by one, `V₀ = 0` and `Vₘ₊₁ = Uₘ`. -/
theorem T_odd_add_one (x : A) (m : Nat) :
    r.eqv (r.add (T r x (m.add m.succ)) r.one)
      (r.mul (r.add x r.one) (r.square (r.sub (V r x m.succ) (V r x m)))) :=
  let d := e0.square.sub .one
  let t := (e0.mul e1).add (d.mul e2)
  let v := e1.add (e0.mul e2)
  law.trans (law.add_congr (T_odd r law x m) (law.symm (norm_state r law x m)))
    (prove r law (.cons x (.cons (T r x m) (.cons (V r x m) (Variables.nil r))))
      (((e1.mul t).add (d.mul (e2.mul v))).add (e1.square.sub (d.mul e2.square)))
      ((e0.add .one).mul (v.sub e2).square) rfl)

/-- Over every commutative ring `T₂ₘ₊₁(x) - 1 = (x - 1)(Uₘ(x) + Uₘ₋₁(x))²`, where
`V` lists the second-kind values shifted by one, `V₀ = 0` and `Vₘ₊₁ = Uₘ`. -/
theorem T_odd_sub_one (x : A) (m : Nat) :
    r.eqv (r.sub (T r x (m.add m.succ)) r.one)
      (r.mul (r.sub x r.one) (r.square (r.add (V r x m.succ) (V r x m)))) :=
  let d := e0.square.sub .one
  let t := (e0.mul e1).add (d.mul e2)
  let v := e1.add (e0.mul e2)
  law.trans (law.sub_congr (T_odd r law x m) (law.symm (norm_state r law x m)))
    (prove r law (.cons x (.cons (T r x m) (.cons (V r x m) (Variables.nil r))))
      (((e1.mul t).add (d.mul (e2.mul v))).sub (e1.square.sub (d.mul e2.square)))
      ((e0.sub .one).mul (v.add e2).square) rfl)

private theorem V_two (x : A) :
    r.eqv (V r x Nat.zero.succ.succ) (r.mul r.two x) :=
  law.trans (V_step r law x .zero)
    (law.trans (law.sub_congr (law.mul_congr (law.refl (r.mul r.two x)) (V_one r law x))
        (law.refl r.zero))
      (prove r law (.cons x (Variables.nil r)) (((Expr.two.mul e0).mul .one).sub .zero)
        (Expr.two.mul e0) rfl))

private theorem V_three (x : A) :
    r.eqv (V r x Nat.zero.succ.succ.succ)
      (r.sub (r.mul (r.square r.two) (r.square x)) r.one) :=
  law.trans (V_step r law x Nat.zero.succ)
    (law.trans (law.sub_congr (law.mul_congr (law.refl (r.mul r.two x)) (V_two r law x))
        (V_one r law x))
      (prove r law (.cons x (Variables.nil r)) (((Expr.two.mul e0).mul (Expr.two.mul e0)).sub .one)
        ((Expr.two.square.mul e0.square).sub .one) rfl))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add in
/-- Over every commutative ring `T₅(x) + 1 = (x + 1)(4x² - 2x - 1)²`. -/
theorem T_five_add_one (x : A) :
    r.eqv (r.add (T r x Nat.zero.succ.succ.succ.succ.succ) r.one)
      (r.mul (r.add x r.one)
        (r.square (r.sub (r.sub (r.mul (r.square r.two) (r.square x)) (r.mul r.two x)) r.one))) :=
  have root := law.trans (law.sub_congr (V_three r law x) (V_two r law x))
    (prove r law (.cons x (Variables.nil r))
      (((Expr.two.square.mul e0.square).sub .one).sub (Expr.two.mul e0))
      (((Expr.two.square.mul e0.square).sub (Expr.two.mul e0)).sub .one) rfl)
  law.trans (T_odd_add_one r law x Nat.zero.succ.succ)
    (law.mul_congr (law.refl (r.add x r.one)) (law.mul_congr root root))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add in
/-- Over every commutative ring `T₅(x) - 1 = (x - 1)(4x² + 2x - 1)²`. -/
theorem T_five_sub_one (x : A) :
    r.eqv (r.sub (T r x Nat.zero.succ.succ.succ.succ.succ) r.one)
      (r.mul (r.sub x r.one)
        (r.square (r.sub (r.add (r.mul (r.square r.two) (r.square x)) (r.mul r.two x)) r.one))) :=
  have root := law.trans (law.add_congr (V_three r law x) (V_two r law x))
    (prove r law (.cons x (Variables.nil r))
      (((Expr.two.square.mul e0.square).sub .one).add (Expr.two.mul e0))
      (((Expr.two.square.mul e0.square).add (Expr.two.mul e0)).sub .one) rfl)
  law.trans (T_odd_sub_one r law x Nat.zero.succ.succ)
    (law.mul_congr (law.refl (r.sub x r.one)) (law.mul_congr root root))

end

end Omega.Chebyshev
