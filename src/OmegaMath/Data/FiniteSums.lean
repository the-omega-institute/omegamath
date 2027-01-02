/-
Copyright (c) 2027 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from the verified Ouroboros zero-axiom core.
-/
module
prelude
public import OmegaInit.RCases

public import OmegaInit.Data.Fin.Lemmas
public import OmegaMath.Data.Int.AxiomFree
public import OmegaInit.Data.Nat.Lemmas

noncomputable section
@[expose] public section

set_option warningAsError true

-- Constructor proposition equalities would introduce propositional extensionality.
set_option genInjectivity false

namespace Omega.FiniteSums

local instance (n m : Nat) : Decidable (Nat.le n m) := Nat.decLe n m
local instance (n m : Nat) : Decidable (Nat.lt n m) := Nat.decLt n m

open Omega.Int.AxiomFree

/-- A finite sum in index order, with no quotient or extensionality. -/
noncomputable def isum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | (Omega.Nat.succ _), f => (Omega.Int.add (isum (fun i => f i.castSucc)) (f (Fin.last _)))

/-- Natural finite sum in the same index order. -/
noncomputable def nsum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | (Omega.Nat.succ _), f => (Omega.Nat.add (nsum (fun i => f i.castSucc)) (f (Fin.last _)))

theorem isum_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, (Omega.Eq (f i) (g i))) :
    (Omega.Eq (isum f) (isum g)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Omega.Eq ((Omega.Int.add (isum (fun i => f i.castSucc)) (f (Fin.last n))))
        ((Omega.Int.add (isum (fun i => g i.castSucc)) (g (Fin.last n)))))
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc),
      h (Fin.last n)]

theorem nsum_congr {n : Nat} (f g : Fin n → Nat) (h : ∀ i, (Omega.Eq (f i) (g i))) :
    (Omega.Eq (nsum f) (nsum g)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Omega.Eq ((Omega.Nat.add (nsum (fun i => f i.castSucc)) (f (Fin.last n))))
        ((Omega.Nat.add (nsum (fun i => g i.castSucc)) (g (Fin.last n)))))
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc),
      h (Fin.last n)]

theorem isum_zero (n : Nat) : (Omega.Eq (isum (n := n) (fun _ => 0)) (0)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Omega.Eq ((Omega.Int.add (isum (fun _ : Fin n => 0)) (0))) (0)); rw [ih]; rfl

theorem isum_add {n : Nat} (f g : Fin n → Int) :
    (Omega.Eq (isum (fun i => (Omega.Int.add (f i) (g i)))) ((Omega.Int.add (isum f) (isum g))))
        := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Omega.Eq ((Omega.Int.add (isum (fun i => (Omega.Int.add (f i.castSucc) (g i.castSucc))
        )) (((Omega.Int.add (f (Fin.last n)) (g (Fin.last n))))))) ((Omega.Int.add
        (((Omega.Int.add (isum (fun i => f i.castSucc)) (f (Fin.last n))))) (((Omega.Int.add (isum
        (fun i => g i.castSucc)) (g (Fin.last n))))))))
    rw [ih, add_assoc, add_assoc]
    exact congrArg (fun x => (Omega.Int.add (isum (fun i => f i.castSucc)) (x)))
      (by rw [← add_assoc, add_comm (isum (fun i => g i.castSucc)) (f (Fin.last n)),
        add_assoc])

theorem isum_mul_left {n : Nat} (a : Int) (f : Fin n → Int) :
    (Omega.Eq (isum (fun i => (Omega.Int.mul (a) (f i)))) ((Omega.Int.mul (a) (isum f)))) := by
  induction n with
  | zero => exact (mul_zero a).symm
  | succ n ih =>
    change (Omega.Eq ((Omega.Int.add (isum (fun i => (Omega.Int.mul (a) (f i.castSucc))))
        ((Omega.Int.mul (a) (f (Fin.last n)))))) ((Omega.Int.mul (a) (((Omega.Int.add (isum (fun i
        => f i.castSucc)) (f (Fin.last n))))))))
    rw [ih, mul_add]

theorem isum_mul_right {n : Nat} (f : Fin n → Int) (a : Int) :
    (Omega.Eq (isum (fun i => (Omega.Int.mul (f i) (a)))) ((Omega.Int.mul (isum f) (a)))) := by
  induction n with
  | zero => exact (zero_mul a).symm
  | succ n ih =>
    change (Omega.Eq ((Omega.Int.add (isum (fun i => (Omega.Int.mul (f i.castSucc) (a))))
        ((Omega.Int.mul (f (Fin.last n)) (a))))) ((Omega.Int.mul (((Omega.Int.add (isum (fun i =>
        f i.castSucc)) (f (Fin.last n))))) (a))))
    rw [ih, add_mul]

theorem isum_swap {n m : Nat} (f : Fin n → Fin m → Int) :
    (Omega.Eq (isum (fun i => isum (fun j => f i j))) (isum (fun j => isum (fun i => f i j)))) := by
  induction n with
  | zero => exact (isum_zero m).symm
  | succ n ih =>
    change (Omega.Eq ((Omega.Int.add (isum (fun i => isum (fun j => f i.castSucc j))) (isum (fun j
        => f (Fin.last n) j)))) (isum (fun j => (Omega.Int.add (isum (fun i => f i.castSucc j)) (f
        (Fin.last n) j)))))
    rw [isum_add, ih]

/-- Constructive elimination of the last index using only natural number cases. -/
def lastCases {n : Nat} {motive : Fin ((Omega.Nat.add (n) (1))) → Sort u}
    (atLast : motive (Fin.last n)) (atCast : ∀ i : Fin n, motive i.castSucc)
    (i : Fin ((Omega.Nat.add (n) (1)))) : motive i := by
  refine (Omega.dite ((Omega.Nat.lt (i.val) (n))) (fun h => ?_) (fun h => ?_))
  next =>
    have he : (Omega.Eq ((⟨i.val, h⟩ : Fin n).castSucc) (i)) := Fin.ext rfl
    exact (Omega.Eq.ndrec (atCast ⟨i.val, h⟩) (he))
  next =>
    have he : (Omega.Eq (i) (Fin.last n)) := Fin.ext
      (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt h))
    exact (Omega.Eq.ndrec (atLast) (he.symm))

private theorem cast_ne_last {n : Nat} (i : Fin n) : (Omega.Ne (i.castSucc) (Fin.last n)) :=
  fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)

/-- A single supported coordinate sums to its coefficient. -/
theorem isum_single {n : Nat} (i : Fin n) (v : Int) :
    (Omega.Eq (isum (fun k => (Omega.ite ((Omega.Eq (k) (i))) (v) (0)))) (v)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine lastCases (motive := fun i => (Omega.Eq (isum (fun k => (Omega.ite ((Omega.Eq (k) (i)))
        (v) (0)))) (v)))
      ?_ (fun j => ?_) i
    next =>
      change (Omega.Eq ((Omega.Int.add (isum (fun k : Fin n => (Omega.ite ((Omega.Eq (k.castSucc)
          (Fin.last n))) (v) (0)))) (((Omega.ite ((Omega.Eq (Fin.last n) (Fin.last n))) (v) (0))))
          )) (v))
      rw [ite_eq_left rfl]
      have hh : (Omega.Eq (isum (fun k : Fin n => (Omega.ite ((Omega.Eq (k.castSucc) (Fin.last n))
          ) (v) (0)))) (0)) :=
        (isum_congr _ (fun _ => 0) (fun k => ite_eq_right (cast_ne_last k))).trans
          (isum_zero n)
      rw [hh, zero_add]
    next =>
      change (Omega.Eq ((Omega.Int.add (isum (fun k : Fin n => (Omega.ite ((Omega.Eq (k.castSucc)
          (j.castSucc))) (v) (0)))) (((Omega.ite ((Omega.Eq (Fin.last n) (j.castSucc))) (v) (0))))
          )) (v))
      have hn : (Omega.Ne (Fin.last n) (j.castSucc)) := fun h => cast_ne_last j h.symm
      rw [ite_eq_right hn, add_zero]
      have hh : (Omega.Eq (isum (fun k : Fin n => (Omega.ite ((Omega.Eq (k.castSucc) (j.castSucc))
          ) (v) (0)))) (isum (fun k : Fin n => (Omega.ite ((Omega.Eq (k) (j))) (v) (0))))) := by
        apply isum_congr
        intro k
        refine (Omega.dite ((Omega.Eq (k) (j))) (fun h => ?_) (fun h => ?_))
        next =>
          cases h
          rw [ite_eq_left rfl, ite_eq_left rfl]
        next =>
          have hc : (Omega.Ne (k.castSucc) (j.castSucc)) := fun hc => h (Fin.ext (congrArg (fun x
              : Fin ((Omega.Nat.add (n) (1))) => x.val) hc))
          rw [ite_eq_right hc, ite_eq_right h]
      rw [hh, ih]

theorem isum_delta_left {n : Nat} (i : Fin n) (f : Fin n → Int) :
    (Omega.Eq (isum (fun k => (Omega.Int.mul (((Omega.ite ((Omega.Eq (i) (k))) (1) (0)))) (f k))))
        (f i)) := by
  have hh : (Omega.Eq (isum (fun k => (Omega.Int.mul (((Omega.ite ((Omega.Eq (i) (k))) (1) (0))))
      (f k)))) (isum (fun k => (Omega.ite ((Omega.Eq (k) (i))) (f i) (0))))) := by
    apply isum_congr
    intro k
    refine (Omega.dite ((Omega.Eq (k) (i))) (fun h => ?_) (fun h => ?_))
    next =>
      cases h
      rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
    next =>
      rw [ite_eq_right (fun hi => h hi.symm), ite_eq_right h, zero_mul]
  rw [hh, isum_single]

theorem isum_delta_right {n : Nat} (i : Fin n) (f : Fin n → Int) :
    (Omega.Eq (isum (fun k => (Omega.Int.mul (f k) (((Omega.ite ((Omega.Eq (k) (i))) (1) (0)))))))
        (f i)) := by
  have hh : (Omega.Eq (isum (fun k => (Omega.Int.mul (f k) (((Omega.ite ((Omega.Eq (k) (i))) (1)
      (0))))))) (isum (fun k => (Omega.ite ((Omega.Eq (k) (i))) (f i) (0))))) := by
    apply isum_congr
    intro k
    refine (Omega.dite ((Omega.Eq (k) (i))) (fun h => ?_) (fun h => ?_))
    next =>
      cases h
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
    next =>
      rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [hh, isum_single]

theorem nsum_zero (n : Nat) : (Omega.Eq (nsum (n := n) (fun _ => 0)) (0)) := by
  induction n with
  | zero => rfl
  | succ n ih => change (Omega.Eq ((Omega.Nat.add (nsum (fun _ : Fin n => 0)) (0))) (0)); rw [ih]

theorem nsum_add {n : Nat} (f g : Fin n → Nat) :
    (Omega.Eq (nsum (fun i => (Omega.Nat.add (f i) (g i)))) ((Omega.Nat.add (nsum f) (nsum g))))
        := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Omega.Eq ((Omega.Nat.add (nsum (fun i => (Omega.Nat.add (f i.castSucc) (g i.castSucc))
        )) (((Omega.Nat.add (f (Fin.last n)) (g (Fin.last n))))))) ((Omega.Nat.add
        (((Omega.Nat.add (nsum (fun i => f i.castSucc)) (f (Fin.last n))))) (((Omega.Nat.add (nsum
        (fun i => g i.castSucc)) (g (Fin.last n))))))))
    rw [ih]
    rw [Int.AxiomFree.CanonicalNat.add_assoc, Int.AxiomFree.CanonicalNat.add_assoc]
    exact congrArg (fun x => (Omega.Nat.add (nsum (fun i => f i.castSucc)) (x)))
      (by rw [← Int.AxiomFree.CanonicalNat.add_assoc, Int.AxiomFree.CanonicalNat.add_comm (nsum
          (fun i => g i.castSucc)) (f (Fin.last n)),
        Int.AxiomFree.CanonicalNat.add_assoc])

theorem nsum_mono {n : Nat} (f g : Fin n → Nat) (h : ∀ i, (Omega.Nat.le (f i) (g i))) :
    (Omega.Nat.le (nsum f) (nsum g)) := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    exact Nat.add_le_add (ih _ _ (fun i => h i.castSucc)) (h (Fin.last n))

theorem nsum_strict {n : Nat} (f g : Fin n → Nat)
    (h : ∀ i, (Omega.Nat.le (f i) (g i))) (witness : (Omega.Exists (fun i => (Omega.Nat.lt (f i)
        (g i))))) : (Omega.Nat.lt (nsum f) (nsum g)) := by
  induction n with
  | zero => obtain ⟨i, _⟩ := witness; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨i, hi⟩ := witness
    refine lastCases (motive := fun i => (Omega.Nat.lt (f i) (g i)) → (Omega.Nat.lt (nsum f) (nsum
        g)))
      ?_ (fun j => ?_) i hi
    next =>
      intro hl
      exact Nat.add_lt_add_of_le_of_lt (nsum_mono _ _ (fun j => h j.castSucc)) hl
    next =>
      intro hj
      exact Nat.add_lt_add_of_lt_of_le (ih _ _ (fun k => h k.castSucc) ⟨j, hj⟩)
        (h (Fin.last n))

theorem nsum_one (n : Nat) : (Omega.Eq (nsum (n := n) (fun _ => 1)) (n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Omega.Eq ((Omega.Nat.add (nsum (fun _ : Fin n => 1)) (1))) ((Omega.Nat.add (n) (1))));
    rw [ih]

theorem nsum_pos_of_exists {n : Nat} (f : Fin n → Nat) (h : (Omega.Exists (fun i => (Omega.Nat.lt
    (0) (f i))))) :
    (Omega.Nat.lt (0) (nsum f)) := by
  have hh := nsum_strict (fun _ : Fin n => 0) f (fun _ => Nat.zero_le _) h
  rw [nsum_zero] at hh
  exact hh

theorem exists_pos_of_nsum_pos {n : Nat} (f : Fin n → Nat) (h : (Omega.Nat.lt (0) (nsum f))) :
    (Omega.Exists (fun i => (Omega.Nat.lt (0) (f i)))) := by
  induction n with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ n ih =>
    refine (Omega.dite ((Omega.Nat.lt (0) (f (Fin.last n)))) (fun hl => ?_) (fun hl => ?_))
    next =>
      exact ⟨Fin.last n, hl⟩
    next =>
      have he : (Omega.Eq (f (Fin.last n)) (0)) := Nat.eq_zero_of_not_pos hl
      change (Omega.Nat.lt (0) ((Omega.Nat.add (nsum (fun i => f i.castSucc)) (f (Fin.last n)))))
          at h
      rw [he, Int.AxiomFree.CanonicalNat.add_zero] at h
      obtain ⟨i, hi⟩ := ih (fun i => f i.castSucc) h
      exact ⟨i.castSucc, hi⟩

theorem nsum_positive_iff {n : Nat} (f : Fin n → Nat) :
    (Omega.Iff ((Omega.Nat.lt (0) (nsum f))) ((Omega.Exists (fun i => (Omega.Nat.lt (0) (f i))))))
        :=
  ⟨exists_pos_of_nsum_pos f, nsum_pos_of_exists f⟩

end Omega.FiniteSums
