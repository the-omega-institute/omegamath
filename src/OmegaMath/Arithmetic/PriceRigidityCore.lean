/-
Copyright (c) 2027 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from the verified Ouroboros zero-axiom core (Lean 4.35.0).
-/
module
prelude
public import OmegaMath.Data.Int.AxiomFree
public import OmegaMath.Data.Int
public import OmegaInit.Data.Int.Order
public import OmegaInit.Data.Nat.Lemmas
public import OmegaInit.Data.Fin.Lemmas
public import OmegaInit.Data.List.Basic
public import OmegaInit.NotationExtra
public import OmegaInit.RCases
public import OmegaMathlib.Data.Nat.Choose.Basic
public import OmegaMath.Combinatorics.TernaryReduction

/-!
Constructive arithmetic bounds for price rigidity: the uniform exponential
inequality from 512 onward, the dimension threshold for `d ≥ 3`, and finite
triangle, square and binary tensor certificates.
-/

noncomputable section
@[expose] public section

set_option genInjectivity false
set_option warningAsError true
set_option maxRecDepth 20000
set_option exponentiation.threshold 10000

namespace Omega.PriceRigidityCore

local instance (n m : Nat) : Decidable (Nat.le n m) := Nat.decLe n m
local instance (n m : Nat) : Decidable (Nat.lt n m) := Nat.decLt n m


private theorem mul_assoc (a b c : Nat) : (Omega.Eq ((Omega.Nat.mul (((Omega.Nat.mul (a) (b))))
    (c))) ((Omega.Nat.mul (a) (((Omega.Nat.mul (b) (c))))))) := Int.AxiomFree.nat_mul_assoc a b c
private theorem add_mul (a b c : Nat) : (Omega.Eq ((Omega.Nat.mul (((Omega.Nat.add (a) (b)))) (c))
    ) ((Omega.Nat.add ((Omega.Nat.mul (a) (c))) ((Omega.Nat.mul (b) (c)))))) :=
    Int.AxiomFree.nat_add_mul a b c

private theorem nat_shuffle (a b c d : Nat) : (Omega.Eq ((Omega.Nat.add (((Omega.Nat.add (a) (b)))
    ) (((Omega.Nat.add (c) (d)))))) ((Omega.Nat.add (((Omega.Nat.add (a) (c)))) (((Omega.Nat.add
    (b) (d))))))) := by
  rw [Int.AxiomFree.CanonicalNat.add_assoc a b ((Omega.Nat.add (c) (d))), ←
      Int.AxiomFree.CanonicalNat.add_assoc b c d, Int.AxiomFree.CanonicalNat.add_comm b c,
    Int.AxiomFree.CanonicalNat.add_assoc c b d, ← Int.AxiomFree.CanonicalNat.add_assoc a c
        ((Omega.Nat.add (b) (d)))]

private theorem nat_same_last (a b c : Nat) : (Omega.Eq ((Omega.Nat.add (((Omega.Nat.add (a) (c)))
    ) (((Omega.Nat.add (b) (c)))))) ((Omega.Nat.add (((Omega.Nat.add (c) (c)))) (((Omega.Nat.add
    (b) (a))))))) := by
  rw [nat_shuffle, Int.AxiomFree.CanonicalNat.add_comm ((Omega.Nat.add (a) (b))) ((Omega.Nat.add
      (c) (c))), Int.AxiomFree.CanonicalNat.add_comm a b]

/-- A small semiring certificate checker, using only primitive integer-free arithmetic. -/
noncomputable def polyEval : List Nat → Nat → Nat
  | Omega.List.nil, _ => 0
  | (Omega.List.cons (a) (p)), x => (Omega.Nat.add (a) ((Omega.Nat.mul (x) (polyEval p x))))

noncomputable def polyAdd : List Nat → List Nat → List Nat
  | Omega.List.nil, q => q
  | p, Omega.List.nil => p
  | (Omega.List.cons (a) (p)),(Omega.List.cons (b) (q)) =>
    (Omega.List.cons (((Omega.Nat.add (a) (b)))) (polyAdd p q))

noncomputable def polyScale (a : Nat) : List Nat → List Nat
  | Omega.List.nil => Omega.List.nil
  | (Omega.List.cons (b) (p)) => (Omega.List.cons (((Omega.Nat.mul (a) (b)))) (polyScale a p))

noncomputable def polyMul : List Nat → List Nat → List Nat
  | Omega.List.nil, _ => Omega.List.nil
  | (Omega.List.cons (a) (p)),q => polyAdd (polyScale a q) ((Omega.List.cons (0) (polyMul p q)))

theorem polyAdd_correct (p q : List Nat) (x : Nat) :
    (Omega.Eq (polyEval (polyAdd p q) x) ((Omega.Nat.add (polyEval p x) (polyEval q x)))) := by
  induction p generalizing q with
  | nil => exact (Int.AxiomFree.CanonicalNat.zero_add _).symm
  | cons a p ih =>
    cases q with
    | nil => exact (Int.AxiomFree.CanonicalNat.add_zero _).symm
    | cons b q =>
      change (Omega.Eq ((Omega.Nat.add ((Omega.Nat.add (a) (b))) ((Omega.Nat.mul (x) (polyEval
          (polyAdd p q) x))))) ((Omega.Nat.add (((Omega.Nat.add (a) ((Omega.Nat.mul (x) (polyEval
          p x)))))) (((Omega.Nat.add (b) ((Omega.Nat.mul (x) (polyEval q x)))))))))
      rw [ih, Int.AxiomFree.CanonicalNat.mul_add]
      exact nat_shuffle _ _ _ _

theorem polyScale_correct (a : Nat) (p : List Nat) (x : Nat) :
    (Omega.Eq (polyEval (polyScale a p) x) ((Omega.Nat.mul (a) (polyEval p x)))) := by
  induction p with
  | nil => exact (Int.AxiomFree.CanonicalNat.mul_zero a).symm
  | cons b p ih =>
    change (Omega.Eq ((Omega.Nat.add ((Omega.Nat.mul (a) (b))) ((Omega.Nat.mul (x) (polyEval
        (polyScale a p) x))))) ((Omega.Nat.mul (a) (((Omega.Nat.add (b) ((Omega.Nat.mul (x)
        (polyEval p x)))))))))
    rw [ih, Int.AxiomFree.CanonicalNat.mul_add, ← mul_assoc x a,
        Int.AxiomFree.CanonicalNat.mul_comm x a, mul_assoc]

theorem polyMul_correct (p q : List Nat) (x : Nat) :
    (Omega.Eq (polyEval (polyMul p q) x) ((Omega.Nat.mul (polyEval p x) (polyEval q x)))) := by
  induction p with
  | nil => exact (Nat.zero_mul _).symm
  | cons a p ih =>
    rw [polyMul, polyAdd_correct, polyScale_correct]
    change (Omega.Eq ((Omega.Nat.add ((Omega.Nat.mul (a) (polyEval q x))) (((Omega.Nat.add (0)
        ((Omega.Nat.mul (x) (polyEval (polyMul p q) x)))))))) ((Omega.Nat.mul (((Omega.Nat.add (a)
        ((Omega.Nat.mul (x) (polyEval p x)))))) (polyEval q x))))
    rw [Int.AxiomFree.CanonicalNat.zero_add, ih, add_mul, mul_assoc]

noncomputable def polyPow (p : List Nat) : Nat → List Nat :=
  Nat.rec (List.cons 1 List.nil) (fun _ previous => polyMul previous p)

theorem polyPow_correct (p : List Nat) (k x : Nat) :
    (Omega.Eq (polyEval (polyPow p k) x) ((Omega.Nat.pow ((polyEval p x)) (k)))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Eq (polyEval (polyMul (polyPow p k) p) x) (Nat.pow (polyEval p x) (Nat.succ k))
    rw [polyMul_correct, ih, Int.AxiomFree.CanonicalNat.pow_succ]

inductive Expr where
  | lit : Nat → Expr
  | var : Expr
  | plus : Expr → Expr → Expr
  | times : Expr → Expr → Expr
  | power : Expr → Nat → Expr

noncomputable def Expr.eval : Expr → Nat → Nat :=
  Expr.rec (motive := fun _ => Nat → Nat)
    (fun a _ => a) (fun x => x)
    (fun _ _ left right x => Nat.add (left x) (right x))
    (fun _ _ left right x => Nat.mul (left x) (right x))
    (fun _ k previous x => Nat.pow (previous x) k)

noncomputable def Expr.normalize : Expr → List Nat :=
  Expr.rec (motive := fun _ => List Nat)
    (fun a => List.cons a List.nil) (List.cons 0 (List.cons 1 List.nil))
    (fun _ _ left right => polyAdd left right)
    (fun _ _ left right => polyMul left right)
    (fun _ k previous => polyPow previous k)

theorem Expr.correct (e : Expr) (x : Nat) : (Omega.Eq (polyEval e.normalize x) (e.eval x)) := by
  induction e with
  | lit a =>
    change (Omega.Eq ((Omega.Nat.add (a) ((Omega.Nat.mul (x) (0))))) (a));
    rw [Int.AxiomFree.CanonicalNat.mul_zero, Int.AxiomFree.CanonicalNat.add_zero]
  | var =>
    change (Omega.Eq ((Omega.Nat.add (0) ((Omega.Nat.mul (x) (((Omega.Nat.add (1) ((Omega.Nat.mul
        (x) (0)))))))))) (x));
    rw [Int.AxiomFree.CanonicalNat.mul_zero, Int.AxiomFree.CanonicalNat.add_zero,
        Int.AxiomFree.CanonicalNat.mul_one, Int.AxiomFree.CanonicalNat.zero_add]
  | plus a b ha hb =>
    change Eq (polyEval (polyAdd a.normalize b.normalize) x) (Nat.add (a.eval x) (b.eval x))
    rw [polyAdd_correct, ha, hb]
  | times a b ha hb =>
    change Eq (polyEval (polyMul a.normalize b.normalize) x) (Nat.mul (a.eval x) (b.eval x))
    rw [polyMul_correct, ha, hb]
  | power a k ha =>
    change Eq (polyEval (polyPow a.normalize k) x) (Nat.pow (a.eval x) k)
    rw [polyPow_correct, ha]

theorem certificate (e f : Expr) (h : (Omega.Eq (e.normalize) (f.normalize))) (x : Nat) :
    (Omega.Eq (e.eval x) (f.eval x)) :=
  (e.correct x).symm.trans ((congrArg (fun p => polyEval p x) h).trans (f.correct x))

open Expr in
private noncomputable def thresholdLeft : Expr := power (plus (lit 25) var) 3
open Expr in
private noncomputable def thresholdRight : Expr := plus (times (lit 27) (power (plus (lit 24) var)
    2))
  (plus (power var 3) (plus (times (lit 48) (power var 2))
    (plus (times (lit 579) var) (lit 73))))

theorem threshold_polynomial (k : Nat) :
    (Omega.Eq ((Omega.Nat.pow (((Omega.Nat.add (25) (k)))) (3))) ((Omega.Nat.add ((Omega.Nat.mul
        (27) ((Omega.Nat.pow (((Omega.Nat.add (24) (k)))) (2))))) (((Omega.Nat.add ((Omega.Nat.pow
        (k) (3))) (((Omega.Nat.add ((Omega.Nat.mul (48) ((Omega.Nat.pow (k) (2)))))
        (((Omega.Nat.add ((Omega.Nat.mul (579) (k))) (73))))))))))))) :=
  certificate thresholdLeft thresholdRight (by exact Omega.of_decide_eq_true rfl) k

/-- The two elementary rational bounds behind the entropy obstruction. -/
theorem three_fifth_lt_two_eighth : (Omega.Nat.lt ((Omega.Nat.pow (3) (5))) ((Omega.Nat.pow (2)
    (8)))) := by
  exact Omega.of_decide_eq_true rfl
theorem five_thirteen_lt_two_tenth : (Omega.Nat.lt (513) ((Omega.Nat.pow (2) (10)))) := by
  exact Omega.of_decide_eq_true rfl

theorem exponent_contradiction_512 : (Omega.Nat.lt ((Omega.Nat.mul ((Omega.Nat.pow (3) (1536)))
    ((Omega.Nat.pow (513) (9))))) ((Omega.Nat.pow (2) (2560)))) := by
  exact Omega.of_decide_eq_true rfl

theorem le_add_witness {a b : Nat} (h : (Omega.Nat.le (a) (b))) : (Omega.Exists (fun k =>
    (Omega.Eq (b) ((Omega.Nat.add (a) (k)))))) := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | @step b h ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨(Omega.Nat.add (k) (1)),congrArg Nat.succ hk⟩

/-- Nonnegative coefficients of the uniform ratio-step remainder. -/
noncomputable def ratioRemainder : List Nat := (Omega.List.cons (11128714275586397773236768)
    ((Omega.List.cons (197548378430870887403040) ((Omega.List.cons (1558297588280228781696)
    ((Omega.List.cons (7169300857449730944) ((Omega.List.cons (21200788874176128)
    ((Omega.List.cons (41789954898720) ((Omega.List.cons (54908298144) ((Omega.List.cons
    (46372176) ((Omega.List.cons (22842) ((Omega.List.cons (5) (Omega.List.nil))))))))))))))))))))

open Expr in
private noncomputable def ratioLeft : Expr := times (lit 32) (power (plus (lit 513) var) 9)
open Expr in
private noncomputable def ratioMain : Expr := times (lit 27) (power (plus (lit 514) var) 9)

/-- A positive-coefficient certificate, uniformly valid above n=512. -/
theorem ratio_polynomial (k : Nat) :
    (Omega.Eq ((Omega.Nat.mul (32) ((Omega.Nat.pow (((Omega.Nat.add (513) (k)))) (9)))))
        ((Omega.Nat.add ((Omega.Nat.mul (27) ((Omega.Nat.pow (((Omega.Nat.add (514) (k)))) (9)))))
        (polyEval ratioRemainder k)))) := by
  have hc : (Omega.Eq (ratioLeft.normalize) (polyAdd ratioMain.normalize ratioRemainder)) := by
    exact Omega.of_decide_eq_true rfl
  have h := congrArg (fun p => polyEval p k) hc
  rw [ratioLeft.correct k, polyAdd_correct, ratioMain.correct k] at h
  exact h

theorem ratio_step {n : Nat} (h : (Omega.Nat.le (512) (n))) :
    (Omega.Nat.lt ((Omega.Nat.mul (27) ((Omega.Nat.pow (((Omega.Nat.add (n) (2)))) (9)))))
        ((Omega.Nat.mul (32) ((Omega.Nat.pow (((Omega.Nat.add (n) (1)))) (9)))))) := by
  obtain ⟨k,rfl⟩ := le_add_witness h
  have hpol := ratio_polynomial k
  have hp : (Omega.Nat.lt (0) (polyEval ratioRemainder k)) := by
    change (Omega.Nat.lt (0) ((Omega.Nat.add (11128714275586397773236768) ((Omega.Nat.mul (k)
        (polyEval (Omega.List.cons (197548378430870887403040) ((Omega.List.cons
        (1558297588280228781696) ((Omega.List.cons (7169300857449730944) ((Omega.List.cons
        (21200788874176128) ((Omega.List.cons (41789954898720) ((Omega.List.cons (54908298144)
        ((Omega.List.cons (46372176) ((Omega.List.cons (22842) ((Omega.List.cons (5)
        (Omega.List.nil)))))))))))))))))) k))))))
    exact Nat.lt_of_lt_of_le (by exact Omega.of_decide_eq_true rfl) (Nat.le_add_right _ _)
  have hl := Nat.add_lt_add_left hp ((Omega.Nat.mul (27) ((Omega.Nat.pow (((Omega.Nat.add (514)
      (k)))) (9)))))
  change Nat.lt (Nat.add (Nat.mul 27 (Nat.pow (Nat.add 514 k) 9)) 0)
    (Nat.add (Nat.mul 27 (Nat.pow (Nat.add 514 k) 9)) (polyEval ratioRemainder k)) at hl
  rw [Int.AxiomFree.CanonicalNat.add_zero, ← hpol] at hl
  have e1 : (Omega.Eq ((Omega.Nat.add ((Omega.Nat.add (512) (k))) (2))) ((Omega.Nat.add (514) (k))
      )) := by
    rw [Int.AxiomFree.CanonicalNat.add_assoc, Int.AxiomFree.CanonicalNat.add_comm k 2, ←
        Int.AxiomFree.CanonicalNat.add_assoc]
  have e2 : (Omega.Eq ((Omega.Nat.add ((Omega.Nat.add (512) (k))) (1))) ((Omega.Nat.add (513) (k))
      )) := by
    rw [Int.AxiomFree.CanonicalNat.add_assoc, Int.AxiomFree.CanonicalNat.add_comm k 1, ←
        Int.AxiomFree.CanonicalNat.add_assoc]
  rw [e1,e2]
  exact hl

private theorem pow_add (a m n : Nat) : (Omega.Eq ((Omega.Nat.pow (a) (((Omega.Nat.add (m) (n)))))
    ) ((Omega.Nat.mul ((Omega.Nat.pow (a) (m))) ((Omega.Nat.pow (a) (n)))))) := by
  induction n with
  | zero =>
    rw [Int.AxiomFree.CanonicalNat.add_zero, Int.AxiomFree.CanonicalNat.pow_zero,
        Int.AxiomFree.CanonicalNat.mul_one]
  | succ n ih =>
    rw [Int.AxiomFree.CanonicalNat.add_succ, Int.AxiomFree.CanonicalNat.pow_succ, ih,
        Int.AxiomFree.CanonicalNat.pow_succ, mul_assoc]

private theorem pow_mul (a m n : Nat) : (Omega.Eq ((Omega.Nat.pow (a) (((Omega.Nat.mul (m) (n)))))
    ) ((Omega.Nat.pow (((Omega.Nat.pow (a) (m)))) (n)))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Int.AxiomFree.CanonicalNat.mul_succ,pow_add,ih,Int.AxiomFree.CanonicalNat.pow_succ]

/-- The large inequality explicitly derived from the two elementary bounds. -/
theorem exponent_contradiction_512_from_elementary
    (h3 : (Omega.Nat.lt ((Omega.Nat.pow (3) (5))) ((Omega.Nat.pow (2) (8))))) (h513 :
        (Omega.Nat.lt (513) ((Omega.Nat.pow (2) (10))))) : (Omega.Nat.lt ((Omega.Nat.mul
        ((Omega.Nat.pow (3) (1536))) ((Omega.Nat.pow (513) (9))))) ((Omega.Nat.pow (2) (2560))))
        := by
  have hpow := Nat.pow_le_pow_left (Nat.le_of_lt h3) 307
  change Nat.le (Nat.pow (Nat.pow 3 5) 307) (Nat.pow (Nat.pow 2 8) 307) at hpow
  rw [← pow_mul,← pow_mul] at hpow
  have h3big : (Omega.Nat.le ((Omega.Nat.pow (3) (1536))) ((Omega.Nat.mul (3) ((Omega.Nat.pow (2)
      (2456)))))) := by
    have ht := Nat.mul_le_mul_left 3 hpow
    have hp : (Omega.Eq ((Omega.Nat.pow (3) (1536))) ((Omega.Nat.mul (3) ((Omega.Nat.pow (3)
        (1535)))))) := by
      rw [Int.AxiomFree.CanonicalNat.pow_succ,Int.AxiomFree.CanonicalNat.mul_comm]
    rw [hp]
    exact ht
  have h513big := Nat.pow_le_pow_left (Nat.le_of_lt h513) 9
  have hb := Nat.mul_le_mul h3big h513big
  exact Nat.lt_of_le_of_lt hb (by exact Omega.of_decide_eq_true rfl)

/-- The integer-exponent quantum non-extension inequality for every n≥512. -/
theorem exponent_contradiction_all {n : Nat} (h : (Omega.Nat.le (512) (n))) :
    (Omega.Nat.lt ((Omega.Nat.mul ((Omega.Nat.pow (3) (((Omega.Nat.mul (3) (n))))))
        ((Omega.Nat.pow (((Omega.Nat.add (n) (1)))) (9))))) ((Omega.Nat.pow (2) (((Omega.Nat.mul
        (5) (n))))))) := by
  obtain ⟨k,rfl⟩ := le_add_witness h
  clear h
  induction k with
  | zero => exact exponent_contradiction_512
  | succ k ih =>
    let n := (Omega.Nat.add (512) (k))
    have hn : (Omega.Nat.le (512) (n)) := Nat.le_add_right 512 k
    have hr := ratio_step hn
    have hp : (Omega.Nat.lt (0) ((Omega.Nat.pow (3) (((Omega.Nat.mul (3) (n))))))) := Nat.pow_pos
        (by exact Omega.of_decide_eq_true rfl)
    have h1 := Nat.mul_lt_mul_of_pos_left hr hp
    change Nat.lt (Nat.mul (Nat.pow 3 (Nat.mul 3 n)) (Nat.mul 27 (Nat.pow (Nat.add n 2) 9)))
      (Nat.mul (Nat.pow 3 (Nat.mul 3 n)) (Nat.mul 32 (Nat.pow (Nat.add n 1) 9))) at h1
    have h2 := Nat.mul_lt_mul_of_pos_right ih (by exact Omega.of_decide_eq_true rfl :
        (Omega.Nat.lt (0) (32)))
    have rearrange : (Omega.Eq ((Omega.Nat.mul ((Omega.Nat.pow (3) (((Omega.Nat.mul (3) (n))))))
        (((Omega.Nat.mul (32) ((Omega.Nat.pow (((Omega.Nat.add (n) (1)))) (9))))))))
        ((Omega.Nat.mul (((Omega.Nat.mul ((Omega.Nat.pow (3) (((Omega.Nat.mul (3) (n))))))
        ((Omega.Nat.pow (((Omega.Nat.add (n) (1)))) (9)))))) (32)))) := by
      rw [← mul_assoc, Int.AxiomFree.CanonicalNat.mul_comm ((Omega.Nat.pow (3) (((Omega.Nat.mul
          (3) (n)))))) 32, mul_assoc,
        Int.AxiomFree.CanonicalNat.mul_comm 32 ((Omega.Nat.mul ((Omega.Nat.pow (3)
            (((Omega.Nat.mul (3) (n)))))) ((Omega.Nat.pow (((Omega.Nat.add (n) (1)))) (9)))))]
    rw [rearrange] at h1
    have res := Nat.lt_trans h1 h2
    change (Omega.Nat.lt ((Omega.Nat.mul ((Omega.Nat.pow (3) (((Omega.Nat.mul (3) (((Omega.Nat.add
        (n) (1))))))))) ((Omega.Nat.pow (((Omega.Nat.add ((Omega.Nat.add (n) (1))) (1)))) (9)))))
        ((Omega.Nat.pow (2) (((Omega.Nat.mul (5) (((Omega.Nat.add (n) (1))))))))))
    rw [Int.AxiomFree.CanonicalNat.mul_succ 3 n, Int.AxiomFree.CanonicalNat.mul_succ 5 n, pow_add
        3, pow_add 2]
    change (Omega.Nat.lt ((Omega.Nat.mul (((Omega.Nat.mul ((Omega.Nat.pow (3) (((Omega.Nat.mul (3)
        (n)))))) (27)))) ((Omega.Nat.pow (((Omega.Nat.add ((Omega.Nat.add (n) (1))) (1)))) (9)))))
        ((Omega.Nat.mul ((Omega.Nat.pow (2) (((Omega.Nat.mul (5) (n)))))) (32))))
    rw [mul_assoc]
    exact res

/-- Exact all-dimensional U_d threshold, with no real arithmetic or approximation. -/
theorem ud_threshold {d : Nat} (hd : (Omega.Nat.le (3) (d))) :
    (Omega.Iff ((Omega.Nat.lt ((Omega.Nat.mul (27) ((Omega.Nat.pow (((Omega.Nat.sub (d) (1)))) (2)
        )))) ((Omega.Nat.pow (d) (3))))) ((Omega.Nat.le (25) (d)))) := by
  constructor
  next =>
    intro h
    refine dite (Omega.Nat.le (25) (d)) (fun h25 => ?_) (fun h25 => ?_)
    next =>
      exact h25
    next =>
      have hlt : (Omega.Nat.lt (d) (25)) := Nat.lt_of_not_ge h25
      have cert : ∀ i : Fin 25, (Omega.Nat.le (3) (i.val)) → (Omega.Not ((Omega.Nat.lt
          ((Omega.Nat.mul (27) ((Omega.Nat.pow (((Omega.Nat.sub (i.val) (1)))) (2)))))
          ((Omega.Nat.pow (i.val) (3)))))) := by
        exact Omega.of_decide_eq_true rfl
      exact False.elim (cert ⟨d,hlt⟩ hd h)
  next =>
    intro h25
    obtain ⟨k,rfl⟩ := le_add_witness h25
    have he : (Omega.Eq ((Omega.Nat.sub ((Omega.Nat.add (25) (k))) (1))) ((Omega.Nat.add (24) (k))
        )) := by
      rw [Int.AxiomFree.CanonicalNat.add_comm 25 k]
      change (Omega.Eq (Nat.pred ((Omega.Nat.add (k) (25)))) ((Omega.Nat.add (24) (k))))
      change (Omega.Eq (Nat.pred ((Omega.Nat.add ((Omega.Nat.add (k) (24))) (1)))) ((Omega.Nat.add
          (24) (k))))
      rw [Int.AxiomFree.CanonicalNat.add_comm k 24]
      rfl
    rw [he, threshold_polynomial]
    apply Nat.lt_add_of_pos_right
    exact Nat.lt_of_lt_of_le (by exact Omega.of_decide_eq_true rfl : (Omega.Nat.lt (0) (73)))
      (Nat.le_trans (Nat.le_add_left 73 ((Omega.Nat.mul (579) (k))))
        (Nat.le_trans (Nat.le_add_left ((Omega.Nat.add ((Omega.Nat.mul (579) (k))) (73)))
            ((Omega.Nat.mul (48) ((Omega.Nat.pow (k) (2))))))
          (Nat.le_add_left ((Omega.Nat.add ((Omega.Nat.mul (48) ((Omega.Nat.pow (k) (2)))))
              (((Omega.Nat.add ((Omega.Nat.mul (579) (k))) (73)))))) ((Omega.Nat.pow (k) (3))))))

/-- Integer triangle data retain scale exactly: these are doubled arms. -/
structure Triangle where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  triangle0 : (Omega.Nat.le (w0) ((Omega.Nat.add (w1) (w2))))
  triangle1 : (Omega.Nat.le (w1) ((Omega.Nat.add (w0) (w2))))
  triangle2 : (Omega.Nat.le (w2) ((Omega.Nat.add (w0) (w1))))

noncomputable def arm0 (t : Triangle) : Nat := (Omega.Nat.sub ((Omega.Nat.add (t.w1) (t.w2)))
    (t.w0))
noncomputable def arm1 (t : Triangle) : Nat := (Omega.Nat.sub ((Omega.Nat.add (t.w0) (t.w2)))
    (t.w1))
noncomputable def arm2 (t : Triangle) : Nat := (Omega.Nat.sub ((Omega.Nat.add (t.w0) (t.w1)))
    (t.w2))

private theorem sub_add_cancel {a b : Nat} (h : (Omega.Nat.le (b) (a))) : (Omega.Eq
    ((Omega.Nat.add ((Omega.Nat.sub (a) (b))) (b))) (a)) := by
  obtain ⟨k,rfl⟩ := le_add_witness h
  clear h
  have hs : (Omega.Eq ((Omega.Nat.sub ((Omega.Nat.add (b) (k))) (b))) (k)) := by
    induction b with
    | zero => exact Int.AxiomFree.CanonicalNat.zero_add k
    | succ b ih =>
      rw [Int.AxiomFree.CanonicalNat.succ_add, Int.AxiomFree.CanonicalNat.succ_sub_succ_eq_sub, ih]
  rw [hs, Int.AxiomFree.CanonicalNat.add_comm]

theorem doubled_arms_nonnegative (t : Triangle) :
    (Omega.And ((Omega.Nat.le (0) (arm0 t))) ((Omega.And ((Omega.Nat.le (0) (arm1 t)))
        ((Omega.Nat.le (0) (arm2 t)))))) :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem doubled_arm0_exact (t : Triangle) : (Omega.Eq ((Omega.Nat.add (arm0 t) (t.w0)))
    ((Omega.Nat.add (t.w1) (t.w2)))) :=
  sub_add_cancel t.triangle0

theorem doubled_arm1_exact (t : Triangle) : (Omega.Eq ((Omega.Nat.add (arm1 t) (t.w1)))
    ((Omega.Nat.add (t.w0) (t.w2)))) :=
  sub_add_cancel t.triangle1

theorem doubled_arm2_exact (t : Triangle) : (Omega.Eq ((Omega.Nat.add (arm2 t) (t.w2)))
    ((Omega.Nat.add (t.w0) (t.w1)))) :=
  sub_add_cancel t.triangle2

private theorem add_cancel (a b c : Nat) (h : (Omega.Eq ((Omega.Nat.add (a) (c))) ((Omega.Nat.add
    (b) (c))))) : (Omega.Eq (a) (b)) := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

theorem doubled_wire_recovery01 (t : Triangle) :
    Eq (Nat.add (arm0 t) (arm1 t)) (Nat.mul 2 t.w2) :=
  add_cancel _ _ (Nat.add t.w0 t.w1)
    ((nat_shuffle (arm0 t) (arm1 t) t.w0 t.w1).trans
      ((Eq.map₂ Nat.add (doubled_arm0_exact t) (doubled_arm1_exact t)).trans
        ((nat_same_last t.w1 t.w0 t.w2).trans
          (congrArg (fun z => Nat.add z (Nat.add t.w0 t.w1))
            (Int.AxiomFree.CanonicalNat.two_mul t.w2).symm))))

theorem doubled_wire_recovery02 (t : Triangle) :
    Eq (Nat.add (arm0 t) (arm2 t)) (Nat.mul 2 t.w1) :=
  add_cancel _ _ (Nat.add t.w0 t.w2)
    ((nat_shuffle (arm0 t) (arm2 t) t.w0 t.w2).trans
      ((Eq.map₂ Nat.add (doubled_arm0_exact t) (doubled_arm2_exact t)).trans
        ((congrArg (fun z => Nat.add z (Nat.add t.w0 t.w1))
          (Int.AxiomFree.CanonicalNat.add_comm t.w1 t.w2)).trans
          ((nat_same_last t.w2 t.w0 t.w1).trans
            (congrArg (fun z => Nat.add z (Nat.add t.w0 t.w2))
              (Int.AxiomFree.CanonicalNat.two_mul t.w1).symm)))))

theorem doubled_wire_recovery12 (t : Triangle) :
    Eq (Nat.add (arm1 t) (arm2 t)) (Nat.mul 2 t.w0) :=
  add_cancel _ _ (Nat.add t.w1 t.w2)
    ((nat_shuffle (arm1 t) (arm2 t) t.w1 t.w2).trans
      ((Eq.map₂ Nat.add (doubled_arm1_exact t) (doubled_arm2_exact t)).trans
        ((nat_shuffle t.w0 t.w2 t.w0 t.w1).trans
          (Eq.map₂ Nat.add (Int.AxiomFree.CanonicalNat.two_mul t.w0).symm
            (Int.AxiomFree.CanonicalNat.add_comm t.w2 t.w1)))))

theorem int_doubled_arm0_exact (t : Triangle) :
    (Omega.Eq ((Omega.Int.sub (((Omega.Int.add (Int.ofNat t.w1) (Int.ofNat t.w2)))) (Int.ofNat
        t.w0))) (Int.ofNat (arm0 t))) := by
  have h := congrArg Int.ofNat (doubled_arm0_exact t)
  change (Omega.Eq ((Omega.Int.add (Int.ofNat (arm0 t)) (Int.ofNat t.w0))) ((Omega.Int.add
      (Int.ofNat t.w1) (Int.ofNat t.w2)))) at h
  have h' := congrArg (fun a : Int => (Omega.Int.add (a) ((Omega.Int.neg ((Int.ofNat t.w0)))))) h
  rw [Int.AxiomFree.add_assoc, Int.AxiomFree.add_right_neg, Int.AxiomFree.add_zero] at h'
  exact h'.symm

theorem int_doubled_arm0_nonnegative (t : Triangle) :
    (Omega.Int.le (0) ((Omega.Int.sub (((Omega.Int.add (Int.ofNat t.w1) (Int.ofNat t.w2))))
        (Int.ofNat t.w0)))) := by
  rw [int_doubled_arm0_exact]
  exact Int.natCast_nonneg _

theorem integer_doubling_two_forces_one (d : Int) (h : (Omega.Eq ((Omega.Int.mul (2) (d))) (2))) :
    (Omega.Eq (d) (1)) := by
  have ht : (Omega.Eq ((2 : Int)) ((Omega.Int.add (1) (1)))) := rfl
  rw [ht, Int.AxiomFree.add_mul, Int.AxiomFree.one_mul] at h
  cases d with
  | ofNat n =>
    change (Omega.Eq (Int.ofNat ((Omega.Nat.add (n) (n)))) (Int.ofNat 2)) at h
    have hn := Int.ofNat.inj h
    cases n with
    | zero => exact False.elim (Nat.noConfusion hn)
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        have hb : (Omega.Nat.le (4) ((Omega.Nat.add (((Omega.Nat.add (n) (2)))) (((Omega.Nat.add
            (n) (2))))))) := Nat.add_le_add
          (Nat.le_add_left 2 n) (Nat.le_add_left 2 n)
        rw [hn] at hb
        exact False.elim ((by exact Omega.of_decide_eq_true rfl : (Omega.Not (((Omega.Nat.le (4)
            (2)))))) hb)
  | negSucc n =>
    have hz : (Omega.Eq ((Omega.Int.add ((Int.negSucc n)) ((Int.negSucc n)))) (Int.ofNat 2)) := h
    exact False.elim (Int.noConfusion hz)

/-- The equal-largest-sums alternative is incompatible with a square diagonal. -/
theorem square_buneman_equality_impossible (d : Int)
    (hd : (Omega.Eq ((Omega.Int.mul (d) (d))) (2))) :
    (Omega.Not (((Omega.Eq (2) ((Omega.Int.mul (2) (d))))))) := by
  intro h
  have he := integer_doubling_two_forces_one d h.symm
  rw [he] at hd
  exact (by exact Omega.of_decide_eq_true rfl : (Omega.Not (((Omega.Eq ((1 : Int)) (2)))))) hd

private theorem two_times_add_two (d : Int) : (Omega.Eq ((Omega.Int.mul (2) (d))) ((Omega.Int.add
    ((Omega.Int.mul (2) (((Omega.Int.sub (d) (2)))))) (4)))) := by
  change (Omega.Eq ((Omega.Int.mul (2) (d))) ((Omega.Int.add ((Omega.Int.mul (2) (((Omega.Int.add
      (d) ((Omega.Int.neg (2)))))))) (4))))
  rw [Int.AxiomFree.mul_add]
  change (Omega.Eq ((Omega.Int.mul (2) (d))) ((Omega.Int.add ((Omega.Int.add ((Omega.Int.mul (2)
      (d))) (((Omega.Int.neg (4)))))) (4))))
  rw [Int.AxiomFree.add_assoc]
  change (Omega.Eq ((Omega.Int.mul (2) (d))) ((Omega.Int.add ((Omega.Int.mul (2) (d))) (0))))
  exact (Int.AxiomFree.add_zero _).symm

/-- Exact order comparison: d>1 makes the diagonal opposite sum strictly largest. -/
theorem square_diagonal_strict (d : Int) (h : (Omega.Int.lt (1) (d))) : (Omega.Int.lt (2)
    ((Omega.Int.mul (2) (d)))) := by
  have hn : Int.NonNeg ((Omega.Int.sub (d) (2))) := h
  cases he : (Omega.Int.sub (d) (2)) with
  | ofNat n =>
    have hd := two_times_add_two d
    rw [he] at hd
    change Int.NonNeg ((Omega.Int.sub ((Omega.Int.mul (2) (d))) (3)))
    rw [hd]
    change Int.NonNeg ((Omega.Int.add (((Omega.Int.add ((Omega.Int.mul (2) (Int.ofNat n))) (4))))
        (((Omega.Int.neg (3))))))
    rw [Int.AxiomFree.add_assoc]
    change Int.NonNeg (Int.ofNat ((Omega.Nat.add ((Omega.Nat.mul (2) (n))) (1))))
    exact Int.NonNeg.mk _
  | negSucc n =>
    rw [he] at hn
    exact False.elim (Int.not_nonneg_negSucc n hn)

/-- A strictly larger diagonal gives a unique strictly largest opposite-pair sum.
The hypothesis is stated in exact doubled units, avoiding an irrational Int diagonal. -/
theorem square_unique_largest (d : Int) (h : (Omega.Int.lt (2) ((Omega.Int.mul (2) (d))))) :
    (Omega.And ((Omega.Int.lt ((2 : Int)) ((Omega.Int.mul (2) (d))))) ((Omega.Int.lt ((2 : Int))
        ((Omega.Int.mul (2) (d)))))) := ⟨h,h⟩


/-- Arbitrary integer-scaled triangle inequalities, including rational metrics
represented after multiplication by a common positive denominator. -/
structure IntegerTriangle where
  w0 : Int
  w1 : Int
  w2 : Int
  triangle0 : (Omega.Int.le (w0) ((Omega.Int.add (w1) (w2))))
  triangle1 : (Omega.Int.le (w1) ((Omega.Int.add (w0) (w2))))
  triangle2 : (Omega.Int.le (w2) ((Omega.Int.add (w0) (w1))))

noncomputable def doubledStar0 (t : IntegerTriangle) : Int := (Omega.Int.sub ((Omega.Int.add
    (t.w1) (t.w2))) (t.w0))
noncomputable def doubledStar1 (t : IntegerTriangle) : Int := (Omega.Int.sub ((Omega.Int.add
    (t.w0) (t.w2))) (t.w1))
noncomputable def doubledStar2 (t : IntegerTriangle) : Int := (Omega.Int.sub ((Omega.Int.add
    (t.w0) (t.w1))) (t.w2))

private theorem int_sub_zero (x : Int) : (Omega.Eq ((Omega.Int.sub (x) (0))) (x)) :=
    Int.AxiomFree.add_zero x

theorem integer_star_arms_nonnegative (t : IntegerTriangle) :
    (Omega.And ((Omega.Int.le (0) (doubledStar0 t))) ((Omega.And ((Omega.Int.le (0) (doubledStar1
        t))) ((Omega.Int.le (0) (doubledStar2 t)))))) := by
  have h0 : (Omega.Int.le (0) (doubledStar0 t)) := by
    change Int.NonNeg ((Omega.Int.sub (doubledStar0 t) (0)))
    rw [int_sub_zero]
    exact t.triangle0
  have h1 : (Omega.Int.le (0) (doubledStar1 t)) := by
    change Int.NonNeg ((Omega.Int.sub (doubledStar1 t) (0)))
    rw [int_sub_zero]
    exact t.triangle1
  have h2 : (Omega.Int.le (0) (doubledStar2 t)) := by
    change Int.NonNeg ((Omega.Int.sub (doubledStar2 t) (0)))
    rw [int_sub_zero]
    exact t.triangle2
  exact ⟨h0,h1,h2⟩

private theorem star_recovery_algebra (x y z : Int) : (Omega.Eq ((Omega.Int.add (((Omega.Int.sub
    ((Omega.Int.add (y) (z))) (x)))) (((Omega.Int.sub ((Omega.Int.add (x) (z))) (y))))))
    ((Omega.Int.mul (2) (z)))) := by
  change (Omega.Eq ((Omega.Int.add (((Omega.Int.add ((Omega.Int.add (y) (z))) ((Omega.Int.neg (x))
      )))) (((Omega.Int.add ((Omega.Int.add (x) (z))) ((Omega.Int.neg (y)))))))) ((Omega.Int.mul
      (2) (z))))
  refine Eq.trans (b := Int.add z z) ?_ ?_
  next =>
      have shuffle (a b c d : Int) : (Omega.Eq ((Omega.Int.add (((Omega.Int.add (a) (b))))
          (((Omega.Int.add (c) (d)))))) ((Omega.Int.add (((Omega.Int.add (a) (c))))
          (((Omega.Int.add (b) (d))))))) := by
        rw [Int.AxiomFree.add_assoc a b ((Omega.Int.add (c) (d))), ← Int.AxiomFree.add_assoc b c d,
          Int.AxiomFree.add_comm b c, Int.AxiomFree.add_assoc c b d,
          ← Int.AxiomFree.add_assoc a c ((Omega.Int.add (b) (d)))]
      rw [shuffle ((Omega.Int.add (y) (z))) ((Omega.Int.neg (x))) ((Omega.Int.add (x) (z)))
          ((Omega.Int.neg (y))), shuffle y z x z,
        Int.AxiomFree.add_assoc ((Omega.Int.add (y) (x))) ((Omega.Int.add (z) (z)))
            ((Omega.Int.add ((Omega.Int.neg (x))) ((Omega.Int.neg (y))))),
        Int.AxiomFree.add_comm ((Omega.Int.add (z) (z))) ((Omega.Int.add ((Omega.Int.neg (x)))
            ((Omega.Int.neg (y))))),
        ← Int.AxiomFree.add_assoc ((Omega.Int.add (y) (x))) ((Omega.Int.add ((Omega.Int.neg (x)))
            ((Omega.Int.neg (y))))) ((Omega.Int.add (z) (z))),
        Int.AxiomFree.add_assoc y x ((Omega.Int.add ((Omega.Int.neg (x))) ((Omega.Int.neg (y))))),
        ← Int.AxiomFree.add_assoc x ((Omega.Int.neg (x))) ((Omega.Int.neg (y))),
            Int.AxiomFree.add_right_neg,
        Int.AxiomFree.zero_add,Int.AxiomFree.add_right_neg,Int.AxiomFree.zero_add]
  next =>
      have h2 : (Omega.Eq ((2 : Int)) ((Omega.Int.add (1) (1)))) := rfl
      rw [h2,Int.AxiomFree.add_mul,Int.AxiomFree.one_mul]

theorem integer_wire_recovery01 (t : IntegerTriangle) :
    (Omega.Eq ((Omega.Int.add (doubledStar0 t) (doubledStar1 t))) ((Omega.Int.mul (2) (t.w2)))) :=
        star_recovery_algebra _ _ _

theorem integer_wire_recovery02 (t : IntegerTriangle) :
    (Omega.Eq ((Omega.Int.add (doubledStar0 t) (doubledStar2 t))) ((Omega.Int.mul (2) (t.w1)))) :=
        by
  change (Omega.Eq ((Omega.Int.add (((Omega.Int.sub ((Omega.Int.add (t.w1) (t.w2))) (t.w0))))
      (((Omega.Int.sub ((Omega.Int.add (t.w0) (t.w1))) (t.w2)))))) ((Omega.Int.mul (2) (t.w1))))
  rw [Int.AxiomFree.add_comm t.w1 t.w2]
  exact star_recovery_algebra _ _ _

theorem integer_wire_recovery12 (t : IntegerTriangle) :
    (Omega.Eq ((Omega.Int.add (doubledStar1 t) (doubledStar2 t))) ((Omega.Int.mul (2) (t.w0)))) :=
        by
  change (Omega.Eq ((Omega.Int.add (((Omega.Int.sub ((Omega.Int.add (t.w0) (t.w2))) (t.w1))))
      (((Omega.Int.sub ((Omega.Int.add (t.w0) (t.w1))) (t.w2)))))) ((Omega.Int.mul (2) (t.w0))))
  rw [Int.AxiomFree.add_comm t.w0 t.w2,Int.AxiomFree.add_comm t.w0 t.w1]
  exact star_recovery_algebra _ _ _

/-!
The existing `TernaryReduction.w` supplies the one-excitation tensor, while
`TernaryReduction.permDet` already proves the permanent/determinant coefficient
congruence at every triple of sites. The six permutation values and their
inverses are already provided by `FiniteHeap.Perm`; they need no second carrier
or enumeration here. The new construction below acts linearly on coefficients,
rather than permuting support points or complementing their labels.
-/

open NotAllEqual (Triple)

/-- The canonical one-excitation tensor, reduced to its binary coefficients. -/
noncomputable def wCoefficient (s : Triple) : F2 :=
  TernaryReduction.reduce (TernaryReduction.w
    (TernaryReduction.triple s.fst s.snd.fst s.snd.snd))

/-- The local basis shear e0↦e0+e1, e1↦e1 on the first tensor leg. -/
noncomputable def shearA (f : Triple → F2) (s : Triple) : F2 :=
  match s.fst with
  | .zero => f s
  | .one => (f ⟨.zero,s.snd.fst,s.snd.snd⟩).add (f s)

/-- The same coefficient shear on the second leg. -/
noncomputable def shearB (f : Triple → F2) (s : Triple) : F2 :=
  match s.snd.fst with
  | .zero => f s
  | .one => (f ⟨s.fst,.zero,s.snd.snd⟩).add (f s)

/-- The same coefficient shear on the third leg. -/
noncomputable def shearC (f : Triple → F2) (s : Triple) : F2 :=
  match s.snd.snd with
  | .zero => f s
  | .one => (f ⟨s.fst,s.snd.fst,.zero⟩).add (f s)

/-- Apply the three local shears to the tensor coefficients. -/
noncomputable def tensorShear (f : Triple → F2) : Triple → F2 :=
  shearA (shearB (shearC f))

private theorem add_twice (a b : F2) : (Omega.Eq (a.add (a.add b)) (b)) :=
  (F2.add_assoc a a b).symm.trans
    ((congrArg (fun x => x.add b) (F2.add_self a)).trans rfl)

theorem shearA_inverse (f : Triple → F2) (s : Triple) : (Omega.Eq (shearA (shearA f) s) (f s)) := by
  rcases s with ⟨a,b,c⟩
  cases a
  next =>
    rfl
  next =>
    exact add_twice (f ⟨.zero,b,c⟩) (f ⟨.one,b,c⟩)

theorem shearB_inverse (f : Triple → F2) (s : Triple) : (Omega.Eq (shearB (shearB f) s) (f s)) := by
  rcases s with ⟨a,b,c⟩
  cases b
  next =>
    rfl
  next =>
    exact add_twice (f ⟨a,.zero,c⟩) (f ⟨a,.one,c⟩)

theorem shearC_inverse (f : Triple → F2) (s : Triple) : (Omega.Eq (shearC (shearC f) s) (f s)) := by
  rcases s with ⟨a,b,c⟩
  cases c
  next =>
    rfl
  next =>
    exact add_twice (f ⟨a,b,.zero⟩) (f ⟨a,b,.one⟩)

theorem shearA_congr (f g : Triple → F2) (h : ∀ s, (Omega.Eq (f s) (g s))) (s : Triple) :
    (Omega.Eq (shearA f s) (shearA g s)) := by unfold shearA; rw [h,h]

theorem shearB_congr (f g : Triple → F2) (h : ∀ s, (Omega.Eq (f s) (g s))) (s : Triple) :
    (Omega.Eq (shearB f s) (shearB g s)) := by unfold shearB; rw [h,h]

theorem shearC_congr (f g : Triple → F2) (h : ∀ s, (Omega.Eq (f s) (g s))) (s : Triple) :
    (Omega.Eq (shearC f s) (shearC g s)) := by unfold shearC; rw [h,h]

/-- Reverse the order of the three involutive local coefficient shears. -/
noncomputable def tensorUnshear (f : Triple → F2) : Triple → F2 :=
  shearC (shearB (shearA f))

theorem tensor_unshear_shear (f : Triple → F2) (s : Triple) :
    (Omega.Eq (tensorUnshear (tensorShear f) s) (f s)) := by
  have ha : ∀ t, (Omega.Eq (shearA (tensorShear f) t) (shearB (shearC f) t)) :=
    shearA_inverse (shearB (shearC f))
  have hb : ∀ t, (Omega.Eq (shearB (shearA (tensorShear f)) t) (shearC f t)) := fun t =>
    (shearB_congr _ _ ha t).trans (shearB_inverse (shearC f) t)
  exact (shearC_congr _ _ hb s).trans (shearC_inverse f s)

theorem tensor_shear_unshear (f : Triple → F2) (s : Triple) :
    (Omega.Eq (tensorShear (tensorUnshear f) s) (f s)) := by
  have hc : ∀ t, (Omega.Eq (shearC (tensorUnshear f) t) (shearB (shearA f) t)) :=
    shearC_inverse (shearB (shearA f))
  have hb : ∀ t, (Omega.Eq (shearB (shearC (tensorUnshear f)) t) (shearA f t)) := fun t =>
    (shearB_congr _ _ hc t).trans (shearB_inverse (shearA f) t)
  exact (shearA_congr _ _ hb s).trans (shearA_inverse f s)

/-- Local coefficient shear transforms W₃ into the full odd-parity tensor.
This is not a support-point bijection: linear superposition changes support size. -/
theorem w_tensor_shear_odd (s : Triple) :
    (Omega.Eq (tensorShear wCoefficient s) ((s.fst.add s.snd.fst).add s.snd.snd)) := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

/-- Exchange the two basis labels only in the first leg. -/
noncomputable def complementFirst (s : Triple) : Triple :=
  ⟨NotAllEqual.flipBit s.fst,s.snd.fst,s.snd.snd⟩

/-- Exchanging one leg after the coefficient shear gives the full even-parity tensor. -/
theorem w_tensor_shear_even (s : Triple) :
    (Omega.Eq (tensorShear wCoefficient (complementFirst s)) (NotAllEqual.flipBit ((s.fst.add
        s.snd.fst).add s.snd.snd))) := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

/-- The degree-two cut has fifteen coefficients. -/
theorem choose_six_two : (Omega.Eq (Nat.choose 6 2) (15)) := by
  have one : ∀ n : Nat, Eq (Nat.choose n 1) n :=
    Nat.rec (motive := fun n => Eq (Nat.choose n 1) n)
      (Nat.choose_zero_succ 0)
      (fun n ih => (Nat.choose_succ_succ n 0).trans
        ((Eq.map₂ Nat.add (Nat.choose_zero_right n) ih).trans
          ((Int.AxiomFree.CanonicalNat.add_comm 1 n).trans rfl)))
  have step (n k : Nat) (h : Eq (Nat.choose n 2) k) :
      Eq (Nat.choose (Nat.succ n) 2) (Nat.add n k) :=
    (Nat.choose_succ_succ n 1).trans (Eq.map₂ Nat.add (one n) h)
  exact step 5 10 (step 4 6 (step 3 3 (step 2 1 (step 1 0
    (step 0 0 (Nat.choose_zero_succ 1))))))

/-- Fifteen cut coefficients exceed the nine entries of a three-by-three matrix. -/
theorem cut_rank_trap : (Omega.Nat.lt ((Omega.Nat.mul (3) (3))) (Nat.choose 6 2)) := by
  rw [choose_six_two]
  exact Omega.of_decide_eq_true rfl

end Omega.PriceRigidityCore
