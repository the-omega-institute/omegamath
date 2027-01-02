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
public import OmegaInit.Data.Bool
public import OmegaInit.Data.Nat.Lemmas

noncomputable section
@[expose] public section

set_option warningAsError true

-- Constructor proposition equalities would introduce propositional extensionality.
set_option genInjectivity false

namespace Omega.FiniteChains

/-- A finite Boolean-valued partial order. -/
structure FinitePoset (n : Nat) where
  le : Fin n → Fin n → Bool
  refl : ∀ i, (Omega.Eq (le i i) (Omega.Bool.true))
  antisymm : ∀ {i j}, (Omega.Eq (le i j) (Omega.Bool.true)) → (Omega.Eq (le j i) (Omega.Bool.true)
      ) → (Omega.Eq (i) (j))
  trans : ∀ {i j k}, (Omega.Eq (le i j) (Omega.Bool.true)) → (Omega.Eq (le j k) (Omega.Bool.true))
      → (Omega.Eq (le i k) (Omega.Bool.true))

/-- A strict causal arrow. -/
def strict {n : Nat} (P : FinitePoset n) (i j : Fin n) : Prop :=
  (Omega.And ((Omega.Eq (P.le i j) (Omega.Bool.true))) ((Omega.Ne (i) (j))))

/-- A chain with exactly the indicated number of strict arrows. -/
inductive Chain {n : Nat} (P : FinitePoset n) : Nat → Fin n → Fin n → Prop
  | nil (i : Fin n) : Chain P 0 i i
  | cons {i k j : Fin n} {m : Nat} :
      strict P i k → Chain P m k j → Chain P ((Omega.Nat.add (m) (1))) i j

/-- The first element, constructed without numeral typeclass arithmetic. -/
def first (n : Nat) : Fin ((Omega.Nat.add (n) (1))) := ⟨0, Nat.zero_lt_succ n⟩

/-- A constructive count on a finite Boolean predicate. -/
noncomputable def finiteCount : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | (Omega.Nat.succ n), p =>
    (Omega.Nat.add ((Bool.toNat (p (first n)))) (finiteCount n (fun i => p i.succ)))

/-- The count of a predicate never exceeds the ambient finite cardinality. -/
theorem finiteCount_le (n : Nat) (p : Fin n → Bool) : (Omega.Nat.le (finiteCount n p) (n)) := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have h := ih (fun i => p i.succ)
    change (Omega.Nat.le ((Omega.Nat.add ((p (first n)).toNat) (finiteCount n (fun i => p i.succ))
        )) ((Omega.Nat.add (n) (1))))
    cases p (first n)
    next =>
      change (Omega.Nat.le ((Omega.Nat.add (0) (finiteCount n (fun i => p i.succ))))
          ((Omega.Nat.add (n) (1))))
      exact Nat.le_trans ((Int.AxiomFree.CanonicalNat.zero_add (finiteCount n (fun i => p i.succ))
          ).symm ▸ h) (Nat.le_succ n)
    next =>
      change (Omega.Nat.le ((Omega.Nat.add (1) (finiteCount n (fun i => p i.succ))))
          ((Omega.Nat.add (n) (1))))
      rw [Int.AxiomFree.CanonicalNat.add_comm 1]
      exact Nat.succ_le_succ h

/-- Pointwise Boolean implication increases finite counts. -/
theorem finiteCount_mono (n : Nat) (p q : Fin n → Bool)
    (h : ∀ i, (Omega.Eq (p i) (Omega.Bool.true)) → (Omega.Eq (q i) (Omega.Bool.true))) :
        (Omega.Nat.le (finiteCount n p) (finiteCount n q)) := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have ht := ih (fun i => p i.succ) (fun i => q i.succ) (fun i => h i.succ)
    have h0 := h (first n)
    have heads : (Omega.Nat.le ((p (first n)).toNat) ((q (first n)).toNat)) := by
      cases hp : p (first n) <;> cases hq : q (first n)
      next =>
        exact Nat.le_refl 0
      next =>
        exact Nat.zero_le 1
      next =>
        exact False.elim (Bool.noConfusion ((hq.symm.trans (h0 hp))))
      next =>
        exact Nat.le_refl 1
    exact Nat.add_le_add heads ht

/-- A strict point of Boolean inclusion strictly increases the finite count. -/
theorem finiteCount_strict (n : Nat) (p q : Fin n → Bool)
    (h : ∀ i, (Omega.Eq (p i) (Omega.Bool.true)) → (Omega.Eq (q i) (Omega.Bool.true)))
    (witness : Fin n) (hp : (Omega.Eq (p witness) (Omega.Bool.false))) (hq : (Omega.Eq (q witness)
        (Omega.Bool.true))) :
    (Omega.Nat.lt (finiteCount n p) (finiteCount n q)) := by
  induction n with
  | zero => exact Fin.elim0 witness
  | succ n ih =>
    rcases witness with ⟨w, hw⟩
    cases w with
    | zero =>
      have ht := finiteCount_mono n (fun i => p i.succ) (fun i => q i.succ)
        (fun i => h i.succ)
      change (Omega.Nat.lt ((Omega.Nat.add ((p (first n)).toNat) (finiteCount n (fun i => p
          i.succ)))) ((Omega.Nat.add ((q (first n)).toNat) (finiteCount n (fun i => q i.succ)))))
      have hp0 : (Omega.Eq (p (first n)) (Omega.Bool.false)) := hp
      have hq0 : (Omega.Eq (q (first n)) (Omega.Bool.true)) := hq
      rw [hp0, hq0]
      change (Omega.Nat.lt ((Omega.Nat.add (0) (finiteCount n (fun i => p i.succ))))
          ((Omega.Nat.add (1) (finiteCount n (fun i => q i.succ)))))
      rw [Int.AxiomFree.CanonicalNat.zero_add, Int.AxiomFree.CanonicalNat.add_comm 1]
      exact Nat.lt_succ_of_le ht
    | succ k =>
      have hk : (Omega.Nat.lt (k) (n)) := Nat.lt_of_succ_lt_succ hw
      have ht := ih (fun i => p i.succ) (fun i => q i.succ)
        (fun i => h i.succ) ⟨k, hk⟩ hp hq
      have h0 := h (first n)
      have heads : (Omega.Nat.le ((p (first n)).toNat) ((q (first n)).toNat)) := by
        cases hp0 : p (first n) <;> cases hq0 : q (first n)
        next =>
          exact Nat.le_refl 0
        next =>
          exact Nat.zero_le 1
        next =>
          exact False.elim (Bool.noConfusion (hq0.symm.trans (h0 hp0)))
        next =>
          exact Nat.le_refl 1
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht _) (Nat.add_le_add_right heads _)

/-- A predicate containing one true point has positive cardinality. -/
theorem finiteCount_positive (n : Nat) (p : Fin n → Bool) (i : Fin n)
    (hi : (Omega.Eq (p i) (Omega.Bool.true))) : (Omega.Nat.lt (0) (finiteCount n p)) := by
  have h := finiteCount_strict n (fun _ => Omega.Bool.false) p
    (fun _ h => Bool.noConfusion h) i rfl hi
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) h

/-- Rank is the exact number of predecessors, including the point itself. -/
def rank {n : Nat} (P : FinitePoset n) (i : Fin n) : Nat :=
  finiteCount n (fun k => P.le k i)

/-- Reflexivity makes every predecessor-count rank positive. -/
theorem rank_positive {n : Nat} (P : FinitePoset n) (i : Fin n) : (Omega.Nat.lt (0) (rank P i)) :=
  finiteCount_positive n _ i (P.refl i)

/-- Every rank is bounded by the number of events. -/
theorem rank_le_size {n : Nat} (P : FinitePoset n) (i : Fin n) : (Omega.Nat.le (rank P i) (n)) :=
  finiteCount_le n _

/-- A strict causal arrow strictly increases predecessor-count rank. -/
theorem rank_strict {n : Nat} (P : FinitePoset n) {i j : Fin n}
    (h : strict P i j) : (Omega.Nat.lt (rank P i) (rank P j)) := by
  apply finiteCount_strict n _ _ (fun _ hk => P.trans hk h.1) j
  next =>
    cases hji : P.le j i with
    | false => rfl
    | true => exact False.elim (h.2 (P.antisymm h.1 hji))
  next =>
    exact P.refl j

/-- Each strict arrow consumes at least one unit of finite rank. -/
theorem chain_rank_growth {n m : Nat} (P : FinitePoset n) {i j : Fin n}
    (h : Chain P m i j) : (Omega.Nat.le ((Omega.Nat.add (rank P i) (m))) (rank P j)) := by
  induction h with
  | nil i => exact Nat.le_refl _
  | @cons i k j m hik hkj ih =>
    have hlt := rank_strict P hik
    have hs : (Omega.Nat.le ((Omega.Nat.add (rank P i) (1))) (rank P k)) := hlt
    have sum : Nat.le (Nat.add (Nat.add (rank P i) 1) m) (rank P j) :=
      Nat.le_trans (Nat.add_le_add_right hs m) ih
    rw [Int.AxiomFree.CanonicalNat.add_assoc, Int.AxiomFree.CanonicalNat.add_comm 1 m] at sum
    exact sum

/-- Strict chains in a poset of size n have fewer than n arrows. -/
theorem chain_length_lt {n m : Nat} (P : FinitePoset n) {i j : Fin n}
    (h : Chain P m i j) : (Omega.Nat.lt (m) (n)) := by
  have hp := rank_positive P i
  have hg := chain_rank_growth P h
  have hb := rank_le_size P j
  have sum := Nat.le_trans hg hb
  have lt : (Omega.Nat.lt (m) ((Omega.Nat.add (rank P i) (m)))) := Nat.lt_add_of_pos_left hp
  exact Nat.lt_of_lt_of_le lt sum

/-- In particular, a strict chain of n arrows cannot exist on n events. -/
theorem no_chain_size {n : Nat} (P : FinitePoset n) (i j : Fin n) :
    (Omega.Not (Chain P n i j)) := by
  intro h
  exact Nat.lt_irrefl n (chain_length_lt P h)

end Omega.FiniteChains
