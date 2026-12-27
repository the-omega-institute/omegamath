/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.BigOperators.Convolution

/-!
Omega original.

Propagation of errors through the recursion of Newton between power sums and the coefficients of a
monic polynomial, without dropping the nonlinear terms. Sequences of integers are used; a rational
problem reduces to them by scaling the term with index `k` by the `k`-th power of a common
denominator.
-/

noncomputable section

@[expose] public section

namespace Omega.NewtonErrorBounds

open Convolution
open Geometry.BargmannGram.Polynomial (Expr)
open NonnegativityCertificate (values nonneg)

/-- The integer `x` has absolute value at most `b`. -/
def Bounded (x b : Int) : Prop := And (x.le b) (x.neg.le b)

private def v (i : Nat) : Expr := .var i

/-- Bounds of two integers add to a bound of the sum. -/
theorem bounded_add {x y a b : Int} (h : Bounded x a) (g : Bounded y b) :
    Bounded (x.add y) (a.add b) :=
  let env := values (.cons x (.cons y (.cons a (.cons b .nil))))
  let sum := (v 2).add (v 3)
  ⟨nonneg env (sum.sub ((v 0).add (v 1))) (.close 0 0 (.cons 1 (.cons 1 .nil)))
      (.cons ((v 2).sub (v 0)) (.cons ((v 3).sub (v 1)) .nil)) rfl ⟨h.left, g.left, True.intro⟩,
    nonneg env (sum.sub ((v 0).add (v 1)).neg) (.close 0 0 (.cons 1 (.cons 1 .nil)))
      (.cons ((v 2).sub (v 0).neg) (.cons ((v 3).sub (v 1).neg) .nil)) rfl
      ⟨h.right, g.right, True.intro⟩⟩

/-- Bounds of two integers multiply to a bound of the product. -/
theorem bounded_mul {x y a b : Int} (h : Bounded x a) (g : Bounded y b) :
    Bounded (x.mul y) (a.mul b) :=
  let env := values (.cons x (.cons y (.cons a (.cons b .nil))))
  let p := (v 2).sub (v 0)
  let p' := (v 2).sub (v 0).neg
  let q := (v 3).sub (v 1)
  let q' := (v 3).sub (v 1).neg
  ⟨nonneg env (((v 2).mul (v 3)).sub ((v 0).mul (v 1))) (.close 1 0 (.cons 1 (.cons 1 .nil)))
      (.cons (p.mul q') (.cons (p'.mul q) .nil)) rfl
      ⟨Int.nonneg_mul h.left g.right, Int.nonneg_mul h.right g.left, True.intro⟩,
    nonneg env (((v 2).mul (v 3)).sub ((v 0).mul (v 1)).neg)
      (.close 1 0 (.cons 1 (.cons 1 .nil))) (.cons (p.mul q) (.cons (p'.mul q') .nil)) rfl
      ⟨Int.nonneg_mul h.left g.left, Int.nonneg_mul h.right g.right, True.intro⟩⟩

private theorem bounded_neg {x b : Int} (h : Bounded x b) : Bounded x.neg b :=
  ⟨h.right, Eq.subst (motive := fun t : Int => t.le b) (Int.neg_neg x).symm h.left⟩

/-- Bounds of the terms of two sequences give a bound of their convolution. -/
theorem bounded_conv (k : Nat) (f g a b : Nat → Int) (hf : ∀ i, Nat.le i k → Bounded (f i) (a i))
    (hg : ∀ i, Nat.le i k → Bounded (g i) (b i)) : Bounded (conv f g k) (conv a b k) :=
  Nat.rec (motive := fun k => ∀ f a : Nat → Int, (∀ i, Nat.le i k → Bounded (f i) (a i)) →
      (∀ i, Nat.le i k → Bounded (g i) (b i)) → Bounded (conv f g k) (conv a b k))
    (fun _ _ hf hg => bounded_mul (hf 0 (Nat.le_refl 0)) (hg 0 (Nat.le_refl 0)))
    (fun k ih f a hf hg => bounded_add
      (bounded_mul (hf 0 (Nat.zero_le _)) (hg k.succ (Nat.le_refl _)))
      (ih (shift f) (shift a) (fun i h => hf i.succ (Nat.succ_le_succ h))
        (fun i h => hg i (Nat.le_succ_of_le h)))) k f a hf hg

/-- The coefficients `c 0 = 1, c 1, …, c d` belong to the power sums `p 0, …, p (d-1)` of orders
`1, …, d`: `k * c k` is minus the sum of `p (i-1) * c (k-i)` over `1 ≤ i ≤ k`. -/
def Newton (d : Nat) (p c : Nat → Int) : Prop :=
  And (Eq (c 0) Int.one) (∀ k, Nat.lt k d → Eq (weighted c k) (conv p c k).neg)

/-- The numbers `B` with `B 0 = 1` satisfy `k * B k ≥` the sum of `e (i-1) * B (k-i)` over
`1 ≤ i ≤ k`. Equality is allowed, and so is rounding upwards. -/
def Majorant (d : Nat) (e B : Nat → Int) : Prop :=
  And (Eq (B 0) Int.one) (∀ k, Nat.lt k d → (conv e B k).le (weighted B k))

/-- The bound for the coefficient with index `k`, where `m` bounds the absolute values of the
computed coefficients: `0` for `k = 0` and otherwise the sum of `B j * m (k-j)` over
`1 ≤ j ≤ k`. -/
def coefficientBound (B m : Nat → Int) (k : Nat) : Int :=
  Nat.rec Int.zero (fun k _ => conv (shift B) m k) k

private theorem quotient_newton (d : Nat) (p q c h : Nat → Int) (hc : Newton d p c)
    (hh : Newton d q h) (k : Nat) (hk : Nat.lt k d) :
    Eq (weighted (divide h c) k) (conv (fun i => (p i).sub (q i)) (divide h c) k).neg :=
  let D := divide h c
  let δ := fun i => (p i).sub (q i)
  have whole : ∀ i, Eq (conv D h i) (c i) := conv_divide h hh.left c
  have shifted : ∀ i, Nat.lt i d → Eq (conv (weighted D) h i)
      (conv (fun j => (Int.zero.mul Int.zero).add ((Int.negSucc 0).mul (conv δ D j))) h i) :=
    fun i hi =>
      have product := (weighted_conv D h i).symm.trans
        ((congrArg (Int.ofNat i.succ).mul (whole i.succ)).trans (hc.right i hi))
      have reported : Eq (conv D (weighted h) i) (conv q c i).neg :=
        (conv_congr i D D (weighted h) (fun j => ((Int.negSucc 0).mul (conv q h j)).add
            (Int.zero.mul Int.zero)) (fun _ _ => rfl) (fun j hj =>
              (hh.right j (Nat.lt_of_le_of_lt hj hi)).trans (Expr.certify
                (values (.cons (conv q h j) .nil)) (v 0).neg
                (((Expr.const (.negSucc 0)).mul (v 0)).add
                  ((Expr.const Int.zero).mul (.const Int.zero))) rfl))).trans
          ((conv_comm D _ i).trans ((conv_linear (.negSucc 0) Int.zero (conv q h)
              (fun _ => Int.zero) D i).trans
            ((congrArg (fun t : Int => ((Int.negSucc 0).mul t).add
                (Int.zero.mul (conv (fun _ => Int.zero) D i)))
              ((conv_assoc q h D i).trans (conv_congr i q q _ c (fun _ _ => rfl)
                (fun j _ => (conv_comm h D j).trans (whole j))))).trans
              (Expr.certify (values (.cons (conv q c i)
                (.cons (conv (fun _ => Int.zero) D i) .nil)))
                (((Expr.const (.negSucc 0)).mul (v 0)).add ((Expr.const Int.zero).mul (v 1)))
                (v 0).neg rfl))))
      have difference : Eq (conv δ c i) ((Int.one.mul (conv p c i)).add
          ((Int.negSucc 0).mul (conv q c i))) :=
        (conv_congr i δ _ c c (fun j _ => Expr.certify (values (.cons (p j) (.cons (q j) .nil)))
            ((v 0).sub (v 1)) (((Expr.const Int.one).mul (v 0)).add
              ((Expr.const (.negSucc 0)).mul (v 1))) rfl) (fun _ _ => rfl)).trans
          (conv_linear Int.one (.negSucc 0) p q c i)
      have right : Eq (conv (fun j => (Int.zero.mul Int.zero).add
          ((Int.negSucc 0).mul (conv δ D j))) h i) (conv δ c i).neg :=
        (conv_linear Int.zero (.negSucc 0) (fun _ => Int.zero) (conv δ D) h i).trans
          ((congrArg (fun t : Int => (Int.zero.mul (conv (fun _ => Int.zero) h i)).add
              ((Int.negSucc 0).mul t)) ((conv_assoc δ D h i).trans
                (conv_congr i δ δ _ c (fun _ _ => rfl) (fun j _ => whole j)))).trans
            (Expr.certify (values (.cons (conv δ c i) (.cons (conv (fun _ => Int.zero) h i) .nil)))
              (((Expr.const Int.zero).mul (v 1)).add ((Expr.const (.negSucc 0)).mul (v 0)))
              (v 0).neg rfl))
      (Expr.certify (values (.cons (conv (weighted D) h i)
          (.cons (conv D (weighted h) i) .nil))) (v 0) (((v 0).add (v 1)).sub (v 1)) rfl).trans
        ((Eq.map₂ Int.sub product reported).trans
          ((Expr.certify (values (.cons (conv p c i) (.cons (conv q c i) .nil)))
            ((v 0).neg.sub (v 1).neg) (((Expr.const Int.one).mul (v 0)).add
              ((Expr.const (.negSucc 0)).mul (v 1))).neg rfl).trans
            ((congrArg Int.neg difference.symm).trans right.symm)))
  (conv_cancel h hh.left d (weighted D) _ shifted k hk).trans
    (Expr.certify (values (.cons (conv δ D k) .nil))
      (((Expr.const Int.zero).mul (.const Int.zero)).add ((Expr.const (.negSucc 0)).mul (v 0)))
      (v 0).neg rfl)

private theorem quotient_bounded (d : Nat) (p q c h e B : Nat → Int) (hc : Newton d p c)
    (hh : Newton d q h) (hB : Majorant d e B)
    (error : ∀ i, Nat.lt i d → Bounded ((p i).sub (q i)) (e i)) (k : Nat) (hk : Nat.le k d) :
    ∀ j, Nat.le j k → Bounded (divide h c j) (B j) :=
  let D := divide h c
  have first : Bounded (D 0) (B 0) :=
    Eq.subst (motive := Bounded (c 0)) hB.left.symm
      (Eq.subst (motive := fun t => Bounded t Int.one) hc.left.symm ⟨.mk 0, .mk 2⟩)
  Nat.rec (motive := fun k => Nat.le k d → ∀ j, Nat.le j k → Bounded (D j) (B j))
    (fun _ _ hj => Eq.subst (motive := fun j => Bounded (D j) (B j))
      (Nat.eq_zero_of_le_zero hj).symm first)
    (fun k ih hk j hj => (Nat.eq_or_lt_of_le hj).elim
      (fun e' => Eq.subst (motive := fun j => Bounded (D j) (B j)) e'.symm
        (have sum : Bounded (conv (fun i => (p i).sub (q i)) D k).neg (conv e B k) :=
          bounded_neg (bounded_conv k _ D e B
            (fun i hi => error i (Nat.lt_of_le_of_lt hi hk)) (ih (Nat.le_of_succ_le hk)))
        have weightedBound : Bounded (weighted D k) (conv e B k) :=
          Eq.subst (motive := fun t => Bounded t (conv e B k))
            (quotient_newton d p q c h hc hh k hk).symm sum
        have total := hB.right k hk
        have cancel : ∀ x : Int, ((Int.ofNat k.succ).mul x).le (conv e B k) →
            x.le (B k.succ) := fun x hx =>
          (Int.le_total x (B k.succ)).elim (fun g => g) (fun g => Int.le_of_eq
            (Int.eq_of_mul_eq_mul_left (Int.ofNat_succ_ne_zero k) (Int.le_antisymm
              (Int.le_trans hx total)
              (Int.mul_le_mul_of_nonneg_left g (Int.ofNat_le.mpr (Nat.zero_le _))))))
        ⟨cancel _ weightedBound.left, cancel _ (Eq.subst (motive := fun t : Int =>
          t.le (conv e B k)) (Int.mul_neg (.ofNat k.succ) (D k.succ)).symm weightedBound.right)⟩))
      (fun lt => ih (Nat.le_of_succ_le hk) j (Nat.le_of_succ_le_succ lt))) k hk

/-- If the reported power sums `q` have errors at most `e`, then the coefficients computed from
them have errors at most `coefficientBound B m`, where `m` bounds the computed coefficients. -/
theorem coefficient_error (d : Nat) (p q c h e B m : Nat → Int) (hc : Newton d p c)
    (hh : Newton d q h) (hB : Majorant d e B)
    (error : ∀ i, Nat.lt i d → Bounded ((p i).sub (q i)) (e i))
    (size : ∀ i, Nat.lt i d → Bounded (h i) (m i)) (k : Nat) (hk : Nat.le k d) :
    Bounded ((c k).sub (h k)) (coefficientBound B m k) :=
  let D := divide h c
  Nat.casesOn (motive := fun k => Nat.le k d →
      Bounded ((c k).sub (h k)) (coefficientBound B m k)) k
    (fun _ => Eq.subst (motive := fun t => Bounded t Int.zero)
      ((Int.sub_self Int.one).symm.trans (Eq.map₂ Int.sub hc.left.symm hh.left.symm))
        ⟨.mk 0, .mk 0⟩)
    (fun k hk =>
      have rest : Eq ((c k.succ).sub (h k.succ)) (conv (shift D) h k) :=
        (congrArg (fun t : Int => t.sub (h k.succ)) (conv_divide h hh.left c k.succ).symm).trans
          ((congrArg (fun t : Int => ((t.mul (h k.succ)).add (conv (shift D) h k)).sub (h k.succ))
              hc.left).trans
            (Expr.certify (values (.cons (h k.succ) (.cons (conv (shift D) h k) .nil)))
              ((((Expr.const Int.one).mul (v 0)).add (v 1)).sub (v 0)) (v 1) rfl))
      Eq.subst (motive := fun t => Bounded t (conv (shift B) m k)) rest.symm
        (bounded_conv k (shift D) h (shift B) m
          (fun i hi => quotient_bounded d p q c h e B hc hh hB error d (Nat.le_refl d) i.succ
            (Nat.le_trans (Nat.succ_le_succ hi) hk))
          (fun i hi => size i (Nat.lt_of_le_of_lt hi hk)))) hk

/-- The value of the polynomial with coefficients `c 0, …, c d`, with `c 0` the leading one. -/
def evaluate (c : Nat → Int) (x : Int) (d : Nat) : Int :=
  Nat.rec (c 0) (fun k value => (value.mul x).add (c k.succ)) d

/-- Bounds of the coefficient errors give a bound of the error of the value at `x`, where `y`
bounds the absolute value of `x`. -/
theorem evaluate_error (c h E : Nat → Int) (x y : Int) (hx : Bounded x y) (d : Nat)
    (error : ∀ k, Nat.le k d → Bounded ((c k).sub (h k)) (E k)) :
    Bounded ((evaluate c x d).sub (evaluate h x d)) (evaluate E y d) :=
  Nat.rec (motive := fun d => (∀ k, Nat.le k d → Bounded ((c k).sub (h k)) (E k)) →
      Bounded ((evaluate c x d).sub (evaluate h x d)) (evaluate E y d))
    (fun error => error 0 (Nat.le_refl 0))
    (fun d ih error => Eq.subst (motive := fun t => Bounded t (evaluate E y d.succ))
      (Expr.certify (values (.cons (evaluate c x d) (.cons (evaluate h x d) (.cons x
          (.cons (c d.succ) (.cons (h d.succ) .nil))))))
        ((((v 0).sub (v 1)).mul (v 2)).add ((v 3).sub (v 4)))
        ((((v 0).mul (v 2)).add (v 3)).sub (((v 1).mul (v 2)).add (v 4))) rfl)
      (bounded_add (bounded_mul (ih (fun k hk => error k (Nat.le_succ_of_le hk))) hx)
        (error d.succ (Nat.le_refl _)))) d error

/-- The error of the value of a monic polynomial of degree `d`, computed from reported power sums,
is at most the value of the polynomial of the coefficient bounds at the absolute value. -/
theorem value_error (d : Nat) (p q c h e B m : Nat → Int) (hc : Newton d p c)
    (hh : Newton d q h) (hB : Majorant d e B)
    (error : ∀ i, Nat.lt i d → Bounded ((p i).sub (q i)) (e i))
    (size : ∀ i, Nat.lt i d → Bounded (h i) (m i)) (x y : Int) (hx : Bounded x y) :
    Bounded ((evaluate c x d).sub (evaluate h x d)) (evaluate (coefficientBound B m) y d) :=
  evaluate_error c h _ x y hx d (coefficient_error d p q c h e B m hc hh hB error size)

/-- The first two bounds are `e 0` and `m 1 * e 0 + B 2` with `2 * B 2 = e 0 ^ 2 + e 1`, when the
recursion for `B` holds with equality. -/
theorem first_bounds (e B m : Nat → Int) (h0 : Eq (B 0) Int.one) (hm : Eq (m 0) Int.one)
    (h1 : Eq (weighted B 0) (conv e B 0)) (h2 : Eq (weighted B 1) (conv e B 1)) :
    And (Eq (coefficientBound B m 1) (e 0))
      (And (Eq (coefficientBound B m 2) (((m 1).mul (e 0)).add (B 2)))
        (Eq ((Int.ofNat 2).mul (B 2)) (((e 0).mul (e 0)).add (e 1)))) :=
  have b1 : Eq (B 1) (e 0) := (Int.one_mul (B 1)).symm.trans
    (h1.trans ((congrArg (e 0).mul h0).trans (Int.mul_one (e 0))))
  ⟨(congrArg (B 1).mul hm).trans ((Int.mul_one (B 1)).trans b1),
    (Eq.map₂ (fun a b : Int => (a.mul (m 1)).add ((B 2).mul b)) b1 hm).trans
      (Expr.certify (values (.cons (e 0) (.cons (m 1) (.cons (B 2) .nil))))
        (((v 0).mul (v 1)).add ((v 2).mul (.const Int.one)))
        (((v 1).mul (v 0)).add (v 2)) rfl),
    h2.trans ((Eq.map₂ (fun a b : Int => ((e 0).mul a).add ((e 1).mul b)) b1 h0).trans
      (congrArg ((e 0).mul (e 0)).add (Int.mul_one (e 1))))⟩

/-- The coefficients `1, 0, 0, …`. -/
def unit (k : Nat) : Int := Nat.rec Int.one (fun _ _ => Int.zero) k

private theorem conv_unit (f : Nat → Int) (k : Nat) : Eq (conv f unit k) (f k) :=
  Nat.rec (motive := fun k => ∀ f : Nat → Int, Eq (conv f unit k) (f k))
    (fun f => Int.mul_one (f 0))
    (fun k ih f => (congrArg (fun t : Int => t.add (conv (shift f) unit k)) (Int.mul_zero
      (f 0))).trans
      ((Int.zero_add _).trans (ih (shift f)))) k f

/-- The bounds are attained in every degree. If `B` satisfies its recursion with equality, then `B`
is the sequence of coefficients for the power sums `-e`, the report zero belongs to the
coefficients `1, 0, 0, …`, and every coefficient error equals its bound. -/
theorem bounds_attained (d : Nat) (e B : Nat → Int) (first : Eq (B 0) Int.one)
    (exact : ∀ k, Nat.lt k d → Eq (weighted B k) (conv e B k)) :
    And (Newton d (fun i => (e i).neg) B)
      (And (Newton d (fun _ => Int.zero) unit)
        (∀ k, Eq ((B k).sub (unit k)) (coefficientBound B unit k))) :=
  ⟨⟨first, fun k hk => (exact k hk).trans
      ((Expr.certify (values (.cons (conv e B k) .nil)) (v 0)
        (((Expr.const (.negSucc 0)).mul (v 0)).add ((Expr.const Int.zero).mul (v 0))).neg rfl).trans
        (congrArg Int.neg ((conv_linear (.negSucc 0) Int.zero e e B k).symm.trans
          (conv_congr k _ _ B B (fun i _ => Expr.certify (values (.cons (e i) .nil))
            (((Expr.const (.negSucc 0)).mul (v 0)).add ((Expr.const Int.zero).mul (v 0)))
            (v 0).neg rfl) (fun _ _ => rfl)))))⟩,
    ⟨rfl, fun k _ => (Int.mul_zero _).trans (congrArg Int.neg (conv_unit
      (fun _ => Int.zero) k)).symm⟩,
    fun k => Nat.casesOn (motive := fun k => Eq ((B k).sub (unit k)) (coefficientBound B unit k)) k
      ((congrArg (fun t : Int => t.sub Int.one) first).trans (Int.sub_self Int.one))
      (fun k => (Int.sub_zero (B k.succ)).trans (conv_unit (shift B) k).symm)⟩

/-- Two monic polynomials with equal power sums of the orders `1, …, d` have equal coefficients up
to the index `d`. -/
theorem coefficients_eq_of_powerSums_eq (d : Nat) (p c c' : Nat → Int) (hc : Newton d p c)
    (hc' : Newton d p c') (k : Nat) (hk : Nat.le k d) : Eq (c k) (c' k) :=
  Nat.rec (motive := fun k => Nat.le k d → ∀ j, Nat.le j k → Eq (c j) (c' j))
    (fun _ _ hj => Eq.subst (motive := fun j => Eq (c j) (c' j))
      (Nat.eq_zero_of_le_zero hj).symm (hc.left.trans hc'.left.symm))
    (fun k ih hk j hj => (Nat.eq_or_lt_of_le hj).elim
      (fun e => Eq.subst (motive := fun j => Eq (c j) (c' j)) e.symm
        (Int.eq_of_mul_eq_mul_left (Int.ofNat_succ_ne_zero k) ((hc.right k hk).trans
          ((congrArg Int.neg (conv_congr k p p c c' (fun _ _ => rfl)
            (ih (Nat.le_of_succ_le hk)))).trans (hc'.right k hk).symm))))
      (fun lt => ih (Nat.le_of_succ_le hk) j (Nat.le_of_succ_le_succ lt)))
    k hk k (Nat.le_refl k)

end Omega.NewtonErrorBounds
