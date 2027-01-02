module
prelude

public import OmegaInit.Data.Int.Lemmas
import all OmegaInit.Data.Int.Basic
public import OmegaInit.Data.Nat.Lemmas

noncomputable section
@[expose] public section

set_option warningAsError true

/-
Integer sign-case identities adapted from Lean 4.35.0 Init/Data/Int/Lemmas.lean.
Upstream copyright (c) 2016 Jeremy Avigad. Authors: Jeremy Avigad, Deniz Aydin,
Floris van Doorn, Mario Carneiro. Released under Apache 2.0.
Proofs here are reconstructed using equality transport, with no propositional
extensionality or quotient soundness, and audited independently.
-/

-- Constructor proposition equalities would introduce propositional extensionality.
set_option genInjectivity false

/-! Elementary integer ring laws rebuilt without simplifier proposition extensionality.
The construction follows the sign cases of Lean's integer implementation. -/
namespace Omega.Int.AxiomFree

namespace CanonicalNat

-- Concrete rewrite heads agree on the ordinary and empty-kernel backends.
theorem add_assoc (a b c : Nat) :
    Eq (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c)) := Nat.add_assoc a b c
theorem add_comm (a b : Nat) : Eq (Nat.add a b) (Nat.add b a) := Nat.add_comm a b
theorem zero_add (a : Nat) : Eq (Nat.add 0 a) a := Nat.zero_add a
theorem add_zero (a : Nat) : Eq (Nat.add a 0) a := Nat.add_zero a
theorem mul_add (a b c : Nat) :
    Eq (Nat.mul a (Nat.add b c)) (Nat.add (Nat.mul a b) (Nat.mul a c)) := Nat.mul_add a b c
theorem mul_comm (a b : Nat) : Eq (Nat.mul a b) (Nat.mul b a) := Nat.mul_comm a b
theorem mul_zero (a : Nat) : Eq (Nat.mul a 0) 0 := Nat.mul_zero a
theorem mul_one (a : Nat) : Eq (Nat.mul a 1) a := Nat.mul_one a
theorem pow_succ (a n : Nat) :
    Eq (Nat.pow a (Nat.succ n)) (Nat.mul (Nat.pow a n) a) := Nat.pow_succ a n
theorem pow_zero (a : Nat) : Eq (Nat.pow a 0) 1 := Nat.pow_zero a
theorem add_succ (a b : Nat) :
    Eq (Nat.add a (Nat.succ b)) (Nat.succ (Nat.add a b)) := Nat.add_succ a b
theorem mul_succ (a b : Nat) :
    Eq (Nat.mul a (Nat.succ b)) (Nat.add (Nat.mul a b) a) := Nat.mul_succ a b
theorem succ_add (a b : Nat) :
    Eq (Nat.add (Nat.succ a) b) (Nat.succ (Nat.add a b)) := Nat.succ_add a b
theorem succ_sub_succ_eq_sub (a b : Nat) :
    Eq (Nat.sub (Nat.succ a) (Nat.succ b)) (Nat.sub a b) := Nat.succ_sub_succ_eq_sub a b
theorem two_mul (a : Nat) : Eq (Nat.mul 2 a) (Nat.add a a) := Nat.two_mul a

theorem sub_zero (a : Nat) : Eq (Nat.sub a 0) a := Nat.sub_zero a
theorem zero_sub (a : Nat) : Eq (Nat.sub 0 a) 0 := Nat.zero_sub a

end CanonicalNat


private theorem canonical_negSucc_mul_negOfNat (a b : Nat) :
    Eq (Int.mul (Int.negSucc a) (Int.negOfNat b)) (Int.ofNat (Nat.mul (Nat.add a 1) b)) :=
  Int.negSucc_mul_negOfNat a b

theorem nat_mul_assoc (a b c : Nat) : (Omega.Eq ((Nat.mul ((Nat.mul (a) (b))) (c))) ((Nat.mul (a)
    (((Nat.mul (b) (c))))))) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [CanonicalNat.mul_succ, CanonicalNat.mul_succ, CanonicalNat.mul_add, ih]

theorem nat_add_mul (a b c : Nat) : (Omega.Eq ((Nat.mul (((Nat.add (a) (b)))) (c))) ((Nat.add
    ((Nat.mul (a) (c))) ((Nat.mul (b) (c)))))) := by
  rw [CanonicalNat.mul_comm ((Nat.add (a) (b))) c, CanonicalNat.mul_add, CanonicalNat.mul_comm c
      a, CanonicalNat.mul_comm c b]

private def normalizedDifference (positive negative : Nat) : Int :=
  Int.negOfNat.match_1 (fun _ => Int) negative (fun _ => Int.ofNat positive) Int.negSucc

theorem subNatNat_succ (a b : Nat) :
    (Omega.Eq (Int.subNatNat ((Nat.add (a) (1))) ((Nat.add (b) (1)))) (Int.subNatNat a b)) := by
  exact (congrArg (fun d => normalizedDifference d (Nat.sub (Nat.add b 1) (Nat.add a 1)))
    (CanonicalNat.succ_sub_succ_eq_sub a b)).trans
    (congrArg (normalizedDifference (Nat.sub a b)) (CanonicalNat.succ_sub_succ_eq_sub b a))

theorem subNatNat_zero (a : Nat) : (Omega.Eq (Int.subNatNat a 0) (Int.ofNat a)) := by
  exact (congrArg (normalizedDifference (Nat.sub a 0)) (CanonicalNat.zero_sub a)).trans
    (congrArg Int.ofNat (CanonicalNat.sub_zero a))

theorem zero_subNatNat (a : Nat) : (Omega.Eq (Int.subNatNat 0 a) (Int.negOfNat a)) := by
  cases a <;> rfl

theorem subNatNat_add_add (a b c : Nat) :
    (Omega.Eq (Int.subNatNat ((Nat.add (a) (c))) ((Nat.add (b) (c)))) (Int.subNatNat a b)) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [CanonicalNat.add_succ, CanonicalNat.add_succ, subNatNat_succ, ih]

theorem subNatNat_add_nat (a b c : Nat) :
    (Omega.Eq (Int.subNatNat ((Nat.add (a) (b))) c) ((Int.add (Int.ofNat a) (Int.subNatNat b c))))
        := by
  induction c generalizing b with
  | zero => rw [subNatNat_zero, subNatNat_zero]; rfl
  | succ c ih =>
    cases b with
    | zero => rfl
    | succ b => rw [CanonicalNat.add_succ, subNatNat_succ, subNatNat_succ, ih]

theorem subNatNat_add_neg (a b c : Nat) :
    (Omega.Eq ((Int.add (Int.subNatNat a b) (Int.negSucc c))) (Int.subNatNat a ((Nat.add (b)
        (((Nat.add (c) (1)))))))) := by
  induction a generalizing b with
  | zero =>
    rw [zero_subNatNat, zero_subNatNat]
    cases b with
    | zero =>
      change (Omega.Eq (Int.negSucc c) (Int.negOfNat ((Nat.add (0) (((Nat.add (c) (1))))))));
      rw [CanonicalNat.zero_add];
      rfl
    | succ b =>
      change (Omega.Eq (Int.negSucc ((Nat.add ((Nat.add (b) (c))) (1)))) (Int.negOfNat ((Nat.add
          (((Nat.add (b) (1)))) (((Nat.add (c) (1))))))))
      rw [CanonicalNat.add_assoc b 1 ((Nat.add (c) (1))), CanonicalNat.add_comm 1 ((Nat.add (c)
          (1)))]
      rw [← CanonicalNat.add_assoc, CanonicalNat.add_assoc b c 1]
      rfl
  | succ a ih =>
    cases b with
    | zero => rw [subNatNat_zero, CanonicalNat.zero_add]; rfl
    | succ b =>
      rw [subNatNat_succ, CanonicalNat.succ_add, subNatNat_succ, ih]

theorem add_comm (a b : Int) : (Omega.Eq ((Int.add (a) (b))) ((Int.add (b) (a)))) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => exact congrArg Int.ofNat (CanonicalNat.add_comm a b)
    | negSucc b => rfl
  | negSucc a =>
    cases b with
    | ofNat b => rfl
    | negSucc b =>
      exact congrArg (fun n => Int.negSucc ((Nat.add (n) (1)))) (CanonicalNat.add_comm a b)

theorem add_zero (a : Int) : (Omega.Eq ((Int.add (a) (0))) (a)) := Int.add_zero a

theorem zero_add (a : Int) : (Omega.Eq ((Int.add (0) (a))) (a)) := by rw [add_comm, add_zero]

private theorem add_assoc_nat_nat (a b : Nat) (c : Int) :
    (Omega.Eq ((Int.add (((Int.add (Int.ofNat a) (Int.ofNat b)))) (c))) ((Int.add (Int.ofNat a)
        (((Int.add (Int.ofNat b) (c))))))) := by
  cases c with
  | ofNat c => exact congrArg Int.ofNat (CanonicalNat.add_assoc a b c)
  | negSucc c => exact subNatNat_add_nat a b ((Nat.add (c) (1)))

private theorem add_assoc_neg_neg_nat (a b c : Nat) :
    (Omega.Eq ((Int.add (((Int.add (Int.negSucc a) (Int.negSucc b)))) (Int.ofNat c))) ((Int.add
        (Int.negSucc a) (((Int.add (Int.negSucc b) (Int.ofNat c))))))) := by
  change (Omega.Eq (Int.subNatNat c ((Nat.add (((Nat.add ((Nat.add (a) (b))) (1)))) (1))))
      ((Int.add (Int.negSucc a) (Int.subNatNat c ((Nat.add (b) (1)))))))
  rw [add_comm (Int.negSucc a), subNatNat_add_neg]
  rw [CanonicalNat.add_comm a b, CanonicalNat.add_assoc b a 1, CanonicalNat.add_assoc b 1
      ((Nat.add (a) (1))),
    CanonicalNat.add_comm a 1, CanonicalNat.add_assoc b ((Nat.add (1) (a))) 1,
    CanonicalNat.add_comm ((Nat.add (1) (a))) 1]

theorem add_assoc (a b c : Int) : (Omega.Eq ((Int.add ((Int.add (a) (b))) (c))) ((Int.add (a)
    (((Int.add (b) (c))))))) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => exact add_assoc_nat_nat a b c
    | negSucc b =>
      cases c with
      | ofNat c =>
        rw [add_comm ((Int.add (Int.ofNat a) (Int.negSucc b))), ← add_assoc_nat_nat,
          add_comm (Int.ofNat c) (Int.ofNat a), add_assoc_nat_nat,
          add_comm (Int.negSucc b) (Int.ofNat c)]
      | negSucc c =>
        rw [add_comm ((Int.add (Int.ofNat a) (Int.negSucc b))), add_comm (Int.ofNat a),
          add_comm (Int.ofNat a), ← add_assoc_neg_neg_nat,
          add_comm (Int.negSucc c) (Int.negSucc b)]
  | negSucc a =>
    cases b with
    | ofNat b =>
      cases c with
      | ofNat c =>
        rw [add_comm ((Int.add (Int.negSucc a) (Int.ofNat b))), add_comm (Int.negSucc a),
          ← add_assoc_nat_nat, add_comm (Int.negSucc a), add_comm (Int.ofNat c) (Int.ofNat b)]
      | negSucc c =>
        rw [add_comm ((Int.add (Int.negSucc a) (Int.ofNat b))), ← add_assoc_neg_neg_nat,
          add_comm (Int.ofNat b), ← add_assoc_neg_neg_nat,
          add_comm (Int.negSucc a) (Int.negSucc c)]
    | negSucc b =>
      cases c with
      | ofNat c => exact add_assoc_neg_neg_nat a b c
      | negSucc c =>
        change (Omega.Eq (Int.negSucc ((Nat.add ((Nat.add (((Nat.add ((Nat.add (a) (b))) (1))))
            (c))) (1)))) (Int.negSucc ((Nat.add ((Nat.add (a) (((Nat.add ((Nat.add (b) (c))) (1)))
            ))) (1)))))
        exact congrArg Int.negSucc (by rw [CanonicalNat.add_assoc a b 1,
          CanonicalNat.add_assoc a ((Nat.add (b) (1))) c, CanonicalNat.add_assoc b 1 c,
              CanonicalNat.add_comm 1 c,
          ← CanonicalNat.add_assoc b c 1])

theorem add_left_neg (a : Int) : (Omega.Eq ((Int.add ((Int.neg (a))) (a))) (0)) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => exact Int.subNatNat_self ((Nat.add (n) (1)))
  | negSucc n => exact Int.subNatNat_self ((Nat.add (n) (1)))

theorem mul_comm (a b : Int) : (Omega.Eq ((Int.mul (a) (b))) ((Int.mul (b) (a)))) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => exact congrArg Int.ofNat (CanonicalNat.mul_comm a b)
    | negSucc b => exact congrArg Int.negOfNat (CanonicalNat.mul_comm a ((Nat.add (b) (1))))
  | negSucc a =>
    cases b with
    | ofNat b => exact congrArg Int.negOfNat (CanonicalNat.mul_comm ((Nat.add (a) (1))) b)
    | negSucc b =>
      exact congrArg Int.ofNat (CanonicalNat.mul_comm ((Nat.add (a) (1))) ((Nat.add (b) (1))))

theorem mul_zero (a : Int) : (Omega.Eq ((Int.mul (a) (0))) (0)) := Int.mul_zero a

theorem zero_mul (a : Int) : (Omega.Eq ((Int.mul (0) (a))) (0)) := by rw [mul_comm, mul_zero]

theorem one_mul (a : Int) : (Omega.Eq ((Int.mul (1) (a))) (a)) := Int.one_mul a

theorem mul_one (a : Int) : (Omega.Eq ((Int.mul (a) (1))) (a)) := by rw [mul_comm, one_mul]


theorem add_right_neg (a : Int) : (Omega.Eq ((Int.add (a) ((Int.neg (a))))) (0)) := by
  rw [add_comm, add_left_neg]

theorem add_left_cancel {a b c : Int} (h : (Omega.Eq ((Int.add (a) (b))) ((Int.add (a) (c))))) :
    (Omega.Eq (b) (c)) := by
  have h' := congrArg (fun x => (Int.add ((Int.neg (a))) (x))) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h'
  exact h'

theorem neg_eq_of_add_eq_zero {a b : Int} (h : (Omega.Eq ((Int.add (a) (b))) (0))) : (Omega.Eq
    ((Int.neg (a))) (b)) := by
  have h' := congrArg (fun x => (Int.add ((Int.neg (a))) (x))) h
  rw [← add_assoc, add_left_neg, zero_add, add_zero] at h'
  exact h'.symm

theorem negOfNat_add (a b : Nat) :
    (Omega.Eq ((Int.add (Int.negOfNat a) (Int.negOfNat b))) (Int.negOfNat ((Nat.add (a) (b))))) :=
        by
  cases a with
  | zero => rw [CanonicalNat.zero_add]; exact zero_add _
  | succ a =>
    cases b with
    | zero => rfl
    | succ b =>
      change (Omega.Eq (Int.negSucc ((Nat.add ((Nat.add (a) (b))) (1)))) (Int.negOfNat ((Nat.add
          ((Nat.add (a) (1))) (((Nat.add (b) (1))))))))
      rw [CanonicalNat.add_assoc a 1 ((Nat.add (b) (1))), CanonicalNat.add_comm 1 ((Nat.add (b)
          (1))), ← CanonicalNat.add_assoc]
      rfl

theorem ofNat_mul_negOfNat (a b : Nat) :
    (Omega.Eq ((Int.mul (Int.ofNat a) (Int.negOfNat b))) (Int.negOfNat ((Nat.mul (a) (b))))) := by
  cases b <;> rfl

theorem negOfNat_mul_ofNat (a b : Nat) :
    (Omega.Eq ((Int.mul (Int.negOfNat a) (Int.ofNat b))) (Int.negOfNat ((Nat.mul (a) (b))))) := by
  rw [mul_comm, ofNat_mul_negOfNat, CanonicalNat.mul_comm]

theorem negOfNat_mul_negSucc (a b : Nat) :
    (Omega.Eq ((Int.mul (Int.negOfNat a) (Int.negSucc b))) (Int.ofNat ((Nat.mul (a) (((Nat.add (b)
        (1)))))))) := by
  rw [mul_comm, canonical_negSucc_mul_negOfNat, CanonicalNat.mul_comm]

theorem mul_assoc (a b c : Int) : (Omega.Eq ((Int.mul ((Int.mul (a) (b))) (c))) ((Int.mul (a)
    (((Int.mul (b) (c))))))) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      cases c with
      | ofNat c => exact congrArg Int.ofNat (nat_mul_assoc a b c)
      | negSucc c =>
        change (Omega.Eq (Int.negOfNat ((Nat.mul (((Nat.mul (a) (b)))) (((Nat.add (c) (1)))))))
            ((Int.mul (Int.ofNat a) (Int.negOfNat ((Nat.mul (b) (((Nat.add (c) (1))))))))))
        rw [ofNat_mul_negOfNat, nat_mul_assoc]
    | negSucc b =>
      cases c with
      | ofNat c =>
        change (Omega.Eq ((Int.mul (Int.negOfNat ((Nat.mul (a) (((Nat.add (b) (1))))))) (Int.ofNat
            c))) ((Int.mul (Int.ofNat a) (Int.negOfNat ((Nat.mul (((Nat.add (b) (1)))) (c)))))))
        rw [negOfNat_mul_ofNat, ofNat_mul_negOfNat, nat_mul_assoc]
      | negSucc c =>
        change (Omega.Eq ((Int.mul (Int.negOfNat ((Nat.mul (a) (((Nat.add (b) (1)))))))
            (Int.negSucc c))) (Int.ofNat ((Nat.mul (a) (((Nat.mul (((Nat.add (b) (1)))) (((Nat.add
            (c) (1)))))))))))
        rw [negOfNat_mul_negSucc, nat_mul_assoc]
  | negSucc a =>
    cases b with
    | ofNat b =>
      cases c with
      | ofNat c =>
        change (Omega.Eq ((Int.mul (Int.negOfNat ((Nat.mul (((Nat.add (a) (1)))) (b)))) (Int.ofNat
            c))) (Int.negOfNat ((Nat.mul (((Nat.add (a) (1)))) (((Nat.mul (b) (c))))))))
        rw [negOfNat_mul_ofNat, nat_mul_assoc]
      | negSucc c =>
        change (Omega.Eq ((Int.mul (Int.negOfNat ((Nat.mul (((Nat.add (a) (1)))) (b))))
            (Int.negSucc c))) ((Int.mul (Int.negSucc a) (Int.negOfNat ((Nat.mul (b) (((Nat.add (c)
            (1))))))))))
        rw [negOfNat_mul_negSucc, canonical_negSucc_mul_negOfNat, nat_mul_assoc]
    | negSucc b =>
      cases c with
      | ofNat c =>
        change (Omega.Eq (Int.ofNat ((Nat.mul (((Nat.mul (((Nat.add (a) (1)))) (((Nat.add (b) (1))
            ))))) (c)))) ((Int.mul (Int.negSucc a) (Int.negOfNat ((Nat.mul (((Nat.add (b) (1))))
            (c)))))))
        rw [canonical_negSucc_mul_negOfNat, nat_mul_assoc]
      | negSucc c =>
        exact congrArg Int.negOfNat (nat_mul_assoc ((Nat.add (a) (1))) ((Nat.add (b) (1)))
            ((Nat.add (c) (1))))

/-- Negating a normalized difference swaps its two natural coordinates. -/
theorem neg_subNatNat (a b : Nat) :
    (Omega.Eq ((Int.neg (Int.subNatNat a b))) (Int.subNatNat b a)) := by
  induction a generalizing b with
  | zero =>
    rw [zero_subNatNat, subNatNat_zero]
    change (Omega.Eq ((Int.neg (((Int.neg (Int.ofNat b)))))) (Int.ofNat b))
    exact Int.neg_neg _
  | succ a ih =>
    cases b with
    | zero => rw [subNatNat_zero, zero_subNatNat]; rfl
    | succ b => rw [subNatNat_succ, subNatNat_succ, ih]

/-- Multiplication respects the normalized natural-coordinate difference. -/
theorem ofNat_mul_subNatNat (a b c : Nat) :
    (Omega.Eq ((Int.mul (Int.ofNat a) (Int.subNatNat b c))) (Int.subNatNat ((Nat.mul (a) (b)))
        ((Nat.mul (a) (c))))) := by
  induction b generalizing c with
  | zero =>
    rw [zero_subNatNat, ofNat_mul_negOfNat, CanonicalNat.mul_zero, zero_subNatNat]
  | succ b ih =>
    cases c with
    | zero => rw [subNatNat_zero, CanonicalNat.mul_zero, subNatNat_zero]; rfl
    | succ c => rw [subNatNat_succ, CanonicalNat.mul_succ, CanonicalNat.mul_succ,
        subNatNat_add_add, ih]

theorem neg_mul (a b : Int) : (Omega.Eq ((Int.mul ((Int.neg (a))) (b))) ((Int.neg (((Int.mul (a)
    (b))))))) := by
  cases a with
  | ofNat a =>
    cases a with
    | zero =>
      change (Omega.Eq ((Int.mul ((0 : Int)) (b))) ((Int.neg (((Int.mul ((0 : Int)) (b)))))))
      rw [zero_mul]; rfl
    | succ a =>
      cases b with
      | ofNat b => rfl
      | negSucc b => exact (Int.neg_neg _).symm
  | negSucc a =>
    cases b with
    | ofNat b => exact (Int.neg_neg _).symm
    | negSucc b => rfl

theorem negSucc_mul_subNatNat (a b c : Nat) :
    (Omega.Eq ((Int.mul (Int.negSucc a) (Int.subNatNat b c))) (Int.subNatNat ((Nat.mul (((Nat.add
        (a) (1)))) (c))) ((Nat.mul (((Nat.add (a) (1)))) (b))))) := by
  change (Omega.Eq ((Int.mul ((Int.neg (Int.ofNat ((Nat.add (a) (1)))))) (Int.subNatNat b c))) (_))
  rw [neg_mul, ofNat_mul_subNatNat, neg_subNatNat]

theorem mul_add (a b c : Int) : (Omega.Eq ((Int.mul (a) (((Int.add (b) (c)))))) ((Int.add
    ((Int.mul (a) (b))) ((Int.mul (a) (c)))))) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      cases c with
      | ofNat c => exact congrArg Int.ofNat (CanonicalNat.mul_add a b c)
      | negSucc c =>
        change (Omega.Eq ((Int.mul (Int.ofNat a) (Int.subNatNat b ((Nat.add (c) (1)))))) ((Int.add
            (Int.ofNat ((Nat.mul (a) (b)))) (Int.negOfNat ((Nat.mul (a) (((Nat.add (c) (1)))))))))
            )
        rw [ofNat_mul_subNatNat, ← zero_subNatNat, ← subNatNat_add_nat,
          CanonicalNat.add_zero]; rfl
    | negSucc b =>
      cases c with
      | ofNat c =>
        change (Omega.Eq ((Int.mul (Int.ofNat a) (Int.subNatNat c ((Nat.add (b) (1)))))) ((Int.add
            (Int.negOfNat ((Nat.mul (a) (((Nat.add (b) (1))))))) (Int.ofNat ((Nat.mul (a) (c))))))
            )
        rw [ofNat_mul_subNatNat, add_comm, ← zero_subNatNat,
          ← subNatNat_add_nat, CanonicalNat.add_zero]; rfl
      | negSucc c =>
        change (Omega.Eq (Int.negOfNat ((Nat.mul (a) (((Nat.add (((Nat.add ((Nat.add (b) (c))) (1)
            ))) (1))))))) ((Int.add (Int.negOfNat ((Nat.mul (a) (((Nat.add (b) (1)))))))
            (Int.negOfNat ((Nat.mul (a) (((Nat.add (c) (1))))))))))
        rw [negOfNat_add, ← CanonicalNat.mul_add]
        exact congrArg (fun n => Int.negOfNat ((Nat.mul (a) (n))))
          (by rw [CanonicalNat.add_assoc b 1 ((Nat.add (c) (1))), CanonicalNat.add_comm 1
              ((Nat.add (c) (1))),
            ← CanonicalNat.add_assoc]; rfl)
  | negSucc a =>
    cases b with
    | ofNat b =>
      cases c with
      | ofNat c =>
        change (Omega.Eq (Int.negOfNat ((Nat.mul (((Nat.add (a) (1)))) (((Nat.add (b) (c)))))))
            ((Int.add (Int.negOfNat ((Nat.mul (((Nat.add (a) (1)))) (b)))) (Int.negOfNat ((Nat.mul
            (((Nat.add (a) (1)))) (c)))))))
        rw [negOfNat_add, CanonicalNat.mul_add]
      | negSucc c =>
        change (Omega.Eq ((Int.mul (Int.negSucc a) (Int.subNatNat b ((Nat.add (c) (1))))))
            ((Int.add (Int.negOfNat ((Nat.mul (((Nat.add (a) (1)))) (b)))) (Int.ofNat ((Nat.mul
            (((Nat.add (a) (1)))) (((Nat.add (c) (1))))))))))
        rw [negSucc_mul_subNatNat, add_comm, ← zero_subNatNat,
          ← subNatNat_add_nat, CanonicalNat.add_zero]; rfl
    | negSucc b =>
      cases c with
      | ofNat c =>
        change (Omega.Eq ((Int.mul (Int.negSucc a) (Int.subNatNat c ((Nat.add (b) (1))))))
            ((Int.add (Int.ofNat ((Nat.mul (((Nat.add (a) (1)))) (((Nat.add (b) (1)))))))
            (Int.negOfNat ((Nat.mul (((Nat.add (a) (1)))) (c)))))))
        rw [negSucc_mul_subNatNat, ← zero_subNatNat,
          ← subNatNat_add_nat, CanonicalNat.add_zero]; rfl
      | negSucc c =>
        change (Omega.Eq (Int.ofNat ((Nat.mul (((Nat.add (a) (1)))) (((Nat.add (((Nat.add
            ((Nat.add (b) (c))) (1)))) (1))))))) (Int.ofNat ((Nat.add ((Nat.mul (((Nat.add (a) (1)
            ))) (((Nat.add (b) (1)))))) ((Nat.mul (((Nat.add (a) (1)))) (((Nat.add (c) (1)))))))))
            )
        rw [← CanonicalNat.mul_add]
        exact congrArg (fun n => Int.ofNat ((Nat.mul (((Nat.add (a) (1)))) (n))))
          (by rw [CanonicalNat.add_assoc b 1 ((Nat.add (c) (1))), CanonicalNat.add_comm 1
              ((Nat.add (c) (1))),
            ← CanonicalNat.add_assoc]; rfl)

theorem add_mul (a b c : Int) : (Omega.Eq ((Int.mul (((Int.add (a) (b)))) (c))) ((Int.add
    ((Int.mul (a) (c))) ((Int.mul (b) (c)))))) := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

end Omega.Int.AxiomFree
