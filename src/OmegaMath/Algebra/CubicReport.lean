/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.BigOperators.NewtonErrorBounds

/-!
Omega original.

A cubic polynomial with two roots at distance slightly more than `1/8`, and all reports of its first
three power sums with errors at most `9/1392512`. The signs of the computed polynomial at six
points are correct by a margin larger than the error bound.

Everything is multiplied by powers of a common denominator. With `x = n/16` the polynomial is
`(x-2)^2(x-4) + 9/256`, and its power sums are `8`, `24` and `20453/256`. The scale is
`D = 1392512 t` with a positive integer `t`, and `D = 16 M`. A term with index `k` is multiplied by
`D^k`. Every rational report is covered when `t` is a multiple of its denominators and of `6`.
-/

noncomputable section

@[expose] public section

namespace Omega.CubicReport

open Convolution NewtonErrorBounds
open Geometry.BargmannGram.Polynomial (Expr)
open NonnegativityCertificate (values nonneg)

/-- The factor `M` with `16 M = 1392512 t`. -/
def factor (t : Int) : Int := (Int.ofNat 87032).mul t

/-- The third power of an integer. -/
def cubed (a : Int) : Int := (a.mul a).mul a

/-- The scaled exact power sums. -/
def powerSums (t : Int) : Nat → Int :=
  let m := factor t
  values (.cons ((Int.ofNat 128).mul m) (.cons ((Int.ofNat 6144).mul (m.mul m))
    (.cons ((Int.ofNat 327248).mul (cubed m)) .nil)))

/-- The scaled exact coefficients `1`, `-8`, `20` and `-16 + 9/256`. -/
def coefficients (t : Int) : Nat → Int :=
  let m := factor t
  values (.cons Int.one (.cons ((Int.negSucc 127).mul m)
    (.cons ((Int.ofNat 5120).mul (m.mul m)) (.cons ((Int.negSucc 65391).mul (cubed m)) .nil))))

/-- The scaled error bound `9/1392512` for each of the three power sums. -/
def errors (t : Int) : Nat → Int :=
  let e := (Int.ofNat 9).mul t
  let d := (Int.ofNat 1392512).mul t
  values (.cons e (.cons (e.mul d) (.cons (e.mul (d.mul d)) .nil)))

private def v (i : Nat) : Expr := .var i
private def c (n : Nat) : Expr := .const (.ofNat n)

private theorem three_cases {motive : Nat → Prop} (h0 : motive 0) (h1 : motive 1)
    (h2 : motive 2) (k : Nat) (hk : Nat.lt k 3) : motive k :=
  match k with
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | .succ (.succ (.succ k)) => False.elim (Nat.not_succ_le_zero k
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hk))))

/-- The exact coefficients belong to the exact power sums. -/
theorem newton (t : Int) : Newton 3 (powerSums t) (coefficients t) :=
  let env := values (.cons (factor t) .nil)
  let m := v 0
  let cube := (m.mul m).mul m
  let p0 := (c 128).mul m
  let p1 := (c 6144).mul (m.mul m)
  let p2 := (c 327248).mul cube
  let one : Expr := .const Int.one
  let c1 := (Expr.const (.negSucc 127)).mul m
  let c2 := (c 5120).mul (m.mul m)
  let c3 := (Expr.const (.negSucc 65391)).mul cube
  ⟨rfl, three_cases
    (Expr.certify env ((c 1).mul c1) (p0.mul one).neg rfl)
    (Expr.certify env ((c 2).mul c2) ((p0.mul c1).add (p1.mul one)).neg rfl)
    (Expr.certify env ((c 3).mul c3) ((p0.mul c2).add ((p1.mul c1).add (p2.mul one))).neg rfl)⟩

/-- The value of the exact polynomial at `n/16` is `(n-32)^2 (n-64) + 144`, multiplied by `M^3`. -/
theorem evaluate_exact (t n : Int) :
    Eq (evaluate (coefficients t) (n.mul (factor t)) 3)
      ((((((n.sub (.ofNat 32)).mul (n.sub (.ofNat 32))).mul (n.sub (.ofNat 64))).add
        (.ofNat 144))).mul (cubed (factor t))) :=
  let m := v 0
  let n' := v 1
  let x := n'.mul m
  let cube := (m.mul m).mul m
  Expr.certify (values (.cons (factor t) (.cons n .nil)))
    ((((((Expr.const Int.one).mul x).add ((Expr.const (.negSucc 127)).mul m)).mul x).add
      ((c 5120).mul (m.mul m))).mul x |>.add ((Expr.const (.negSucc 65391)).mul cube))
    ((((((n'.sub (c 32)).mul (n'.sub (c 32))).mul (n'.sub (c 64))).add (c 144))).mul cube) rfl

private theorem bounded_self {a : Int} (h : Int.NonNeg a) : Bounded a a :=
  ⟨Int.le_refl a, nonneg (values (.cons a .nil)) ((v 0).sub (v 0).neg) (.close 0 0 (.cons 2 .nil))
    (.cons (v 0) .nil) rfl ⟨h, True.intro⟩⟩

private theorem bounded_trans {x a b : Int} (h : Bounded x a) (g : a.le b) : Bounded x b :=
  ⟨Int.le_trans h.left g, Int.le_trans h.right g⟩

private theorem bounded_of_error {x y a b : Int} (h : Bounded (x.sub y) a) (g : Bounded x b) :
    Bounded y (b.add a) :=
  let env := values (.cons x (.cons y (.cons a (.cons b .nil))))
  let sum := (v 3).add (v 2)
  ⟨nonneg env (sum.sub (v 1)) (.close 0 0 (.cons 1 (.cons 1 .nil)))
      (.cons ((v 2).sub ((v 0).sub (v 1)).neg) (.cons ((v 3).sub (v 0)) .nil)) rfl
      ⟨h.right, g.left, True.intro⟩,
    nonneg env (sum.sub (v 1).neg) (.close 0 0 (.cons 1 (.cons 1 .nil)))
      (.cons ((v 2).sub ((v 0).sub (v 1))) (.cons ((v 3).sub (v 0).neg) .nil)) rfl
      ⟨h.left, g.right, True.intro⟩⟩

private theorem t_nonneg {t : Int} (positive : Int.lt Int.zero t) : Int.NonNeg t :=
  nonneg (values (.cons t .nil)) (v 0) (.close 0 1 (.cons 1 .nil)) (.cons ((v 0).sub (c 1)) .nil)
    rfl ⟨positive, True.intro⟩

private theorem majorant_values (t : Int) (B : Nat → Int)
    (positive : Int.lt Int.zero t) (first : Eq (B 0) Int.one)
    (exact : ∀ k, Nat.lt k 3 → Eq (weighted B k) (conv (errors t) B k)) :
    And (Bounded (B 1) ((Int.ofNat 9).mul t))
      (And (Bounded (B 2) ((Int.ofNat 6266345).mul (t.mul t)))
        (Bounded (B 3) ((Int.ofNat 5817325407291).mul (cubed t)))) :=
  have ht := t_nonneg positive
  let e := (c 9).mul (v 0)
  let d := (c 1392512).mul (v 0)
  have b1 : Eq (B 1) ((Int.ofNat 9).mul t) := (Int.one_mul (B 1)).symm.trans
    ((exact 0 (Nat.succ_le_succ (Nat.zero_le 2))).trans
      ((congrArg ((Int.ofNat 9).mul t).mul first).trans (Int.mul_one _)))
  have b2 : Eq ((Int.ofNat 2).mul (B 2)) ((Int.ofNat 12532689).mul (t.mul t)) :=
    (exact 1 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1)))).trans
      ((Eq.map₂ (fun a b : Int => (((Int.ofNat 9).mul t).mul a).add
        ((((Int.ofNat 9).mul t).mul ((Int.ofNat 1392512).mul t)).mul b)) b1 first).trans
        (Expr.certify (values (.cons t .nil))
          ((e.mul e).add ((e.mul d).mul (.const Int.one))) ((c 12532689).mul ((v 0).mul (v 0)))
          rfl))
  have b3 : Eq ((Int.ofNat 3).mul (B 3)) (((Int.ofNat 9).mul (t.mul (B 2))).add
      ((Int.ofNat 17451919824768).mul (cubed t))) :=
    (exact 2 (Nat.le_refl 3)).trans
      ((Eq.map₂ (fun a b : Int => (((Int.ofNat 9).mul t).mul (B 2)).add
        ((((((Int.ofNat 9).mul t).mul ((Int.ofNat 1392512).mul t)).mul a).add
          ((((Int.ofNat 9).mul t).mul (((Int.ofNat 1392512).mul t).mul
            ((Int.ofNat 1392512).mul t))).mul b)))) b1 first).trans
        (Expr.certify (values (.cons t (.cons (B 2) .nil)))
          ((e.mul (v 1)).add (((e.mul d).mul e).add ((e.mul (d.mul d)).mul (.const Int.one))))
          (((c 9).mul ((v 0).mul (v 1))).add ((c 17451919824768).mul (((v 0).mul (v 0)).mul (v 0))))
          rfl))
  let sq := (v 0).mul (v 0)
  let cube := sq.mul (v 0)
  let env := values (.cons t (.cons (B 2) (.cons (B 3) .nil)))
  let gap := ((c 12532689).mul sq).sub ((c 2).mul (v 1))
  let gap' := ((c 2).mul (v 1)).sub ((c 12532689).mul sq)
  let r := (((c 9).mul ((v 0).mul (v 1))).add ((c 17451919824768).mul cube)).sub ((c 3).mul (v 2))
  let r' := ((c 3).mul (v 2)).sub
    (((c 9).mul ((v 0).mul (v 1))).add ((c 17451919824768).mul cube))
  have square := Int.nonneg_mul ht ht
  have third := Int.nonneg_mul square ht
  have g := Int.le_of_eq b2
  have g' := Int.le_of_eq b2.symm
  ⟨Eq.subst (motive := fun x => Bounded x ((Int.ofNat 9).mul t)) b1.symm
      (bounded_self (Int.nonneg_mul (.mk 9) ht)),
    ⟨nonneg env (((c 6266345).mul sq).sub (v 1)) (.close 1 0 (.cons 1 (.cons 1 .nil)))
        (.cons gap (.cons sq .nil)) rfl ⟨g, square, True.intro⟩,
      nonneg env (((c 6266345).mul sq).sub (v 1).neg) (.close 1 0 (.cons 1 (.cons 25065379 .nil)))
        (.cons gap' (.cons sq .nil)) rfl ⟨g', square, True.intro⟩⟩,
    ⟨nonneg env (((c 5817325407291).mul cube).sub (v 2))
        (.close 5 0 (.cons 2 (.cons 9 (.cons 9 .nil))))
        (.cons r (.cons (gap.mul (v 0)) (.cons cube .nil))) rfl
        ⟨Int.le_of_eq b3, Int.nonneg_mul g ht, third, True.intro⟩,
      nonneg env (((c 5817325407291).mul cube).sub (v 2).neg)
        (.close 5 0 (.cons 2 (.cons 9 (.cons 69807904887483 .nil))))
        (.cons r' (.cons (gap'.mul (v 0)) (.cons cube .nil))) rfl
        ⟨Int.le_of_eq b3.symm, Int.nonneg_mul g' ht, third, True.intro⟩⟩⟩

/-- For every report of the three power sums with errors at most `9/1392512`, the error bound at
`n/16` with `0 ≤ n ≤ 68` is at most `3/4096`. Here `h` lists the coefficients computed from the
report, `m` their absolute values and `B` the numbers of the error recursion. -/
theorem error_bound (t : Int) (positive : Int.lt Int.zero t) (q h B m : Nat → Int)
    (hh : Newton 3 q h)
    (error : ∀ i, Nat.lt i 3 → Bounded ((powerSums t i).sub (q i)) (errors t i))
    (first : Eq (B 0) Int.one)
    (exact : ∀ k, Nat.lt k 3 → Eq (weighted B k) (conv (errors t) B k))
    (size : ∀ i, Eq (m i) (.ofNat (h i).natAbs)) (n : Nat) (hn : Nat.le n 68) :
    Bounded (evaluate (coefficientBound B m) ((Int.ofNat n).mul (factor t)) 3)
      ((Int.ofNat 3).mul (cubed (factor t))) :=
  have ht := t_nonneg positive
  have square := Int.nonneg_mul ht ht
  have third := Int.nonneg_mul square ht
  match majorant_values t B positive first exact with
  | ⟨b1, b2, b3⟩ =>
    have hB : Majorant 3 (errors t) B := ⟨first, fun k hk => Int.le_of_eq (exact k hk).symm⟩
    have absolute : ∀ x : Int, Bounded x (.ofNat x.natAbs) := fun x =>
      ⟨Int.le_natAbs, Eq.subst (motive := fun k => x.neg.le (.ofNat k)) (Int.natAbs_neg x)
        Int.le_natAbs⟩
    have sizes : ∀ i, Nat.lt i 3 → Bounded (h i) (m i) := fun i _ =>
      Eq.subst (motive := Bounded (h i)) (size i).symm (absolute (h i))
    have abs_le : ∀ i b, Bounded (h i) b → Bounded (m i) b := fun i b g =>
      Eq.subst (motive := fun x => Bounded x b) (size i).symm
        (bounded_trans (bounded_self (.mk _)) ((Int.natAbs_eq (h i)).elim
          (fun e => Eq.subst (motive := fun x : Int => x.le b) e g.left)
          (fun e => Eq.subst (motive := fun x : Int => x.le b)
            ((congrArg Int.neg e).trans (Int.neg_neg _)) g.right)))
    have coefficient := coefficient_error 3 (powerSums t) q (coefficients t) h (errors t) B m
      (newton t) hh hB error sizes
    have m0 : Bounded (m 0) Int.one := abs_le 0 _ (Eq.subst (motive := fun x => Bounded x Int.one)
      hh.left.symm ⟨.mk 0, .mk 2⟩)
    have hM : Int.NonNeg (factor t) := Int.nonneg_mul (.mk 87032) ht
    have c1 : Bounded (coefficients t 1) ((Int.ofNat 128).mul (factor t)) :=
      bounded_mul (x := .negSucc 127) (y := factor t) (a := .ofNat 128) (b := factor t)
        ⟨.mk 256, .mk 0⟩ (bounded_self hM)
    have c2 : Bounded (coefficients t 2)
        ((Int.ofNat 5120).mul ((factor t).mul (factor t))) :=
      bounded_self (Int.nonneg_mul (.mk 5120) (Int.nonneg_mul hM hM))
    have e1 := bounded_mul b1 m0
    have m1 := abs_le 1 _ (bounded_of_error
      (bounded_trans (coefficient 1 (Nat.succ_le_succ (Nat.zero_le 2))) e1.left) c1)
    have e2 := bounded_add (bounded_mul b1 m1) (bounded_mul b2 m0)
    have m2 := abs_le 2 _ (bounded_of_error (bounded_trans
      (coefficient 2 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1)))) e2.left) c2)
    have e3 := bounded_add (bounded_mul b1 m2) (bounded_add (bounded_mul b2 m1) (bounded_mul b3 m0))
    have hx : Bounded ((Int.ofNat n).mul (factor t)) ((Int.ofNat 68).mul (factor t)) :=
      bounded_mul (bounded_trans (bounded_self (.mk n)) (Int.ofNat_le.mpr hn)) (bounded_self hM)
    have total := bounded_add (bounded_mul (bounded_add (bounded_mul (bounded_add (bounded_mul
      (bounded_self (.mk 0)) hx) e1) hx) e2) hx) e3
    let M := (c 87032).mul (v 0)
    let sq := (v 0).mul (v 0)
    let cube := sq.mul (v 0)
    let one : Expr := .const Int.one
    let B1 := (c 9).mul (v 0)
    let B2 := (c 6266345).mul sq
    let B3 := (c 5817325407291).mul cube
    let E1 := B1.mul one
    let M1 := ((c 128).mul M).add E1
    let E2 := (B1.mul M1).add (B2.mul one)
    let M2 := ((c 5120).mul (M.mul M)).add E2
    let E3 := (B1.mul M2).add ((B2.mul M1).add (B3.mul one))
    let X := (c 68).mul M
    let F := (((((((c 0).mul X).add E1).mul X).add E2).mul X).add E3)
    bounded_trans total (nonneg (values (.cons t .nil)) (((c 3).mul ((M.mul M).mul M)).sub F)
      (.close 0 0 (.cons 607356992319434 .nil)) (.cons cube .nil) rfl ⟨third, True.intro⟩)

private theorem seven_le (s : Nat) {a : Int} (h : Int.zero.le a) :
    ((Int.ofNat 7).mul a).le ((Int.ofNat (Nat.add 7 s)).mul a) :=
  Eq.subst (motive := ((Int.ofNat 7).mul a).le) (Int.mul_comm a (.ofNat (Nat.add 7 s)))
    (Eq.subst (motive := fun x : Int => x.le (a.mul (.ofNat (Nat.add 7 s))))
      (Int.mul_comm a (.ofNat 7))
      (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.le_add_right 7 s)) h))

/-- For every report of the three power sums with errors at most `9/1392512`, the value of the
computed polynomial has the signs `-, +, +, -, -, +` at `7/4`, `31/16`, `33/16`, `9/4`, `15/4` and
`17/4`, and its absolute value there is larger than the error bound. -/
theorem certificate_passes (t : Int) (positive : Int.lt Int.zero t) (q h B m : Nat → Int)
    (hh : Newton 3 q h)
    (error : ∀ i, Nat.lt i 3 → Bounded ((powerSums t i).sub (q i)) (errors t i))
    (first : Eq (B 0) Int.one)
    (exact : ∀ k, Nat.lt k 3 → Eq (weighted B k) (conv (errors t) B k))
    (size : ∀ i, Eq (m i) (.ofNat (h i).natAbs)) :
    let value := fun n : Nat => evaluate h ((Int.ofNat n).mul (factor t)) 3
    let bound := fun n : Nat =>
      evaluate (coefficientBound B m) ((Int.ofNat n).mul (factor t)) 3
    And ((bound 28).lt (value 28).neg) (And ((bound 31).lt (value 31))
      (And ((bound 33).lt (value 33)) (And ((bound 36).lt (value 36).neg)
        (And ((bound 60).lt (value 60).neg) ((bound 68).lt (value 68)))))) :=
  have ht := t_nonneg positive
  have hM : Int.NonNeg (factor t) := Int.nonneg_mul (.mk 87032) ht
  have hB : Majorant 3 (errors t) B := ⟨first, fun k hk => Int.le_of_eq (exact k hk).symm⟩
  have sizes : ∀ i, Nat.lt i 3 → Bounded (h i) (m i) := fun i _ =>
    Eq.subst (motive := Bounded (h i)) (size i).symm ⟨Int.le_natAbs,
      Eq.subst (motive := fun k => (h i).neg.le (.ofNat k)) (Int.natAbs_neg (h i)) Int.le_natAbs⟩
  have pos : Int.lt Int.zero (cubed (factor t)) :=
    have hM : Int.lt Int.zero (factor t) := Int.mul_pos (Int.ofNat_lt.mpr
      (Nat.succ_le_succ (Nat.zero_le _))) positive
    Int.mul_pos (Int.mul_pos hM hM) hM
  have cubeNonneg : Int.zero.le (cubed (factor t)) := (NonnegativityCertificate.zero_le_iff _).mpr
    (Int.nonneg_mul (Int.nonneg_mul hM hM) hM)
  let value := fun n : Nat => evaluate h ((Int.ofNat n).mul (factor t)) 3
  let bound := fun n : Nat => evaluate (coefficientBound B m) ((Int.ofNat n).mul (factor t)) 3
  let exactValue := fun n : Nat => evaluate (coefficients t) ((Int.ofNat n).mul (factor t)) 3
  have close : ∀ n : Nat, Bounded ((exactValue n).sub (value n)) (bound n) := fun n =>
    value_error 3 (powerSums t) q (coefficients t) h (errors t) B m (newton t) hh hB error sizes
      _ _ (bounded_self (Int.nonneg_mul (.mk n) hM))
  let cases := fun n k : Nat => values (.cons (exactValue n) (.cons (value n)
    (.cons (bound n) (.cons (cubed (factor t)) .nil)))) k
  have above : ∀ n s : Nat, Nat.le n 68 → Eq (exactValue n)
      ((Int.ofNat (Nat.add 7 s)).mul (cubed (factor t))) → (bound n).lt (value n) :=
    fun n s hn e =>
      have big : ((Int.ofNat 7).mul (cubed (factor t))).le (exactValue n) :=
        Eq.subst (motive := ((Int.ofNat 7).mul (cubed (factor t))).le) e.symm
          (seven_le s cubeNonneg)
      nonneg (cases n) ((v 1).sub ((v 2).add (c 1))) (.close 0 0 (.cons 1 (.cons 2 (.cons 1
          (.cons 1 .nil)))))
        (.cons ((v 2).sub ((v 0).sub (v 1))) (.cons (((c 3).mul (v 3)).sub (v 2))
          (.cons ((v 0).sub ((c 7).mul (v 3))) (.cons ((v 3).sub (c 1)) .nil)))) rfl
        ⟨(close n).left, (error_bound t positive q h B m hh error first exact size n hn).left, big,
          pos, True.intro⟩
  have below : ∀ n s : Nat, Nat.le n 68 → Eq (exactValue n)
      ((Int.ofNat (Nat.add 7 s)).neg.mul (cubed (factor t))) → (bound n).lt (value n).neg :=
    fun n s hn e =>
      have big : ((Int.ofNat 7).mul (cubed (factor t))).le (exactValue n).neg :=
        Eq.subst (motive := ((Int.ofNat 7).mul (cubed (factor t))).le)
          ((Int.neg_neg ((Int.ofNat (Nat.add 7 s)).mul (cubed (factor t)))).symm.trans
            (congrArg Int.neg ((Int.neg_mul (.ofNat (Nat.add 7 s)) (cubed (factor t))).symm.trans
              e.symm)))
          (seven_le s cubeNonneg)
      nonneg (cases n) ((v 1).neg.sub ((v 2).add (c 1))) (.close 0 0 (.cons 1 (.cons 2 (.cons 1
          (.cons 1 .nil)))))
        (.cons ((v 2).sub ((v 0).sub (v 1)).neg) (.cons (((c 3).mul (v 3)).sub (v 2))
          (.cons ((v 0).neg.sub ((c 7).mul (v 3))) (.cons ((v 3).sub (c 1)) .nil)))) rfl
        ⟨(close n).right, (error_bound t positive q h B m hh error first exact size n hn).left, big,
          pos, True.intro⟩
  ⟨below 28 425 (Nat.le_add_right _ 40) (evaluate_exact t (.ofNat 28)), above 31 104
    (Nat.le_add_right _ 37) (evaluate_exact t (.ofNat 31)),
    above 33 106 (Nat.le_add_right _ 35) (evaluate_exact t (.ofNat 33)), below 36 297
      (Nat.le_add_right _ 32) (evaluate_exact t (.ofNat 36)),
    below 60 2985 (Nat.le_add_right _ 8) (evaluate_exact t (.ofNat 60)), above 68 5321
      (Nat.le_add_right _ 0) (evaluate_exact t (.ofNat 68))⟩

end Omega.CubicReport
