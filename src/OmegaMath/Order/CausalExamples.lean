/-
Copyright (c) 2027 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from the verified Ouroboros zero-axiom core.
-/
module
prelude
public import OmegaInit.RCases

public import OmegaMath.Order.FiniteChains
public import OmegaMath.Data.FiniteSums

noncomputable section
@[expose] public section

set_option warningAsError true

-- Constructor proposition equalities would introduce propositional extensionality.
set_option genInjectivity false

namespace Omega.CausalExamples

local instance (n m : Nat) : Decidable (Nat.le n m) := Nat.decLe n m
local instance (n m : Nat) : Decidable (Nat.lt n m) := Nat.decLt n m
open FiniteChains FiniteSums

/-- The three-event total causal order, whose incidence algebra is UT₃. -/
def chain3 : FinitePoset 3 :=
  let relation : Fin 3 → Fin 3 → Bool := fun i j => Omega.Decidable.decide (Omega.Nat.le i.val
      j.val)
  let reflexive : ∀ i, Eq (relation i i) Bool.true := Omega.of_decide_eq_true Omega.rfl
  let antisymmetric : ∀ i j, Eq (relation i j) Bool.true → Eq (relation j i) Bool.true → Eq i j :=
    Omega.of_decide_eq_true Omega.rfl
  let transitive : ∀ i j k, Eq (relation i j) Bool.true → Eq (relation j k) Bool.true → Eq
      (relation i k) Bool.true :=
    Omega.of_decide_eq_true Omega.rfl
  ⟨relation, reflexive, fun {i j} => antisymmetric i j, fun {i j k} => transitive i j k⟩

/-- The causal diamond, with bottom 0, incomparable middle 1 and 2, and top 3. -/
def diamond4 : FinitePoset 4 :=
  let relation : Fin 4 → Fin 4 → Bool := fun i j => Omega.Decidable.decide
    (Or (Eq i.val j.val) (Or (Eq i.val 0) (Eq j.val 3)))
  let reflexive : ∀ i, Eq (relation i i) Bool.true := Omega.of_decide_eq_true Omega.rfl
  let antisymmetric : ∀ i j, Eq (relation i j) Bool.true → Eq (relation j i) Bool.true → Eq i j :=
    Omega.of_decide_eq_true Omega.rfl
  let transitive : ∀ i j k, Eq (relation i j) Bool.true → Eq (relation j k) Bool.true → Eq
      (relation i k) Bool.true :=
    Omega.of_decide_eq_true Omega.rfl
  ⟨relation, reflexive, fun {i j} => antisymmetric i j, fun {i j k} => transitive i j k⟩

/-- A fork: event 0 precedes the incomparable leaves 1 and 2. -/
def fork3 : FinitePoset 3 :=
  let relation : Fin 3 → Fin 3 → Bool := fun i j => Omega.Decidable.decide (Or (Eq i.val j.val)
      (Eq i.val 0))
  let reflexive : ∀ i, Eq (relation i i) Bool.true := Omega.of_decide_eq_true Omega.rfl
  let antisymmetric : ∀ i j, Eq (relation i j) Bool.true → Eq (relation j i) Bool.true → Eq i j :=
    Omega.of_decide_eq_true Omega.rfl
  let transitive : ∀ i j k, Eq (relation i j) Bool.true → Eq (relation j k) Bool.true → Eq
      (relation i k) Bool.true :=
    Omega.of_decide_eq_true Omega.rfl
  ⟨relation, reflexive, fun {i j} => antisymmetric i j, fun {i j k} => transitive i j k⟩

/-- A collider, the order dual of the fork. -/
def collider3 : FinitePoset 3 :=
  let relation : Fin 3 → Fin 3 → Bool := fun i j => Omega.Decidable.decide (Or (Eq i.val j.val)
      (Eq j.val 0))
  let reflexive : ∀ i, Eq (relation i i) Bool.true := Omega.of_decide_eq_true Omega.rfl
  let antisymmetric : ∀ i j, Eq (relation i j) Bool.true → Eq (relation j i) Bool.true → Eq i j :=
    Omega.of_decide_eq_true Omega.rfl
  let transitive : ∀ i j k, Eq (relation i j) Bool.true → Eq (relation j k) Bool.true → Eq
      (relation i k) Bool.true :=
    Omega.of_decide_eq_true Omega.rfl
  ⟨relation, reflexive, fun {i j} => antisymmetric i j, fun {i j k} => transitive i j k⟩

/-- The exact number of supported matrix units in a finite incidence algebra. -/
def basisCount {n : Nat} (P : FinitePoset n) : Nat :=
  nsum (fun i => nsum (fun j => (P.le i j).toNat))

/-- Strict supported matrix units, excluding the diagonal coordinates. -/
def strictCount {n : Nat} (P : FinitePoset n) : Nat :=
  nsum (fun i => nsum (fun j => (Omega.ite ((Omega.Ne (i) (j))) ((P.le i j).toNat) (0))))

/-- A single natural-valued coordinate sums to its coefficient. -/
theorem nsum_single {n : Nat} (i : Fin n) (v : Nat) :
    (Omega.Eq (nsum (fun k => (Omega.ite ((Omega.Eq (k) (i))) (v) (0)))) (v)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine lastCases (motive := fun i => (Omega.Eq (nsum (fun k => (Omega.ite ((Omega.Eq (k) (i)))
        (v) (0)))) (v)))
      ?_ (fun j => ?_) i
    next =>
      change (Omega.Eq ((Omega.Nat.add (nsum (fun k : Fin n => (Omega.ite ((Omega.Eq (k.castSucc)
          (Fin.last n))) (v) (0)))) (((Omega.ite ((Omega.Eq (Fin.last n) (Fin.last n))) (v) (0))))
          )) (v))
      rw [ite_eq_left rfl]
      have hh : (Omega.Eq (nsum (fun k : Fin n => (Omega.ite ((Omega.Eq (k.castSucc) (Fin.last n))
          ) (v) (0)))) (0)) := by
        have hc : ∀ k : Fin n, (Omega.Ne (k.castSucc) (Fin.last n)) :=
          fun k h => Nat.ne_of_lt k.isLt (congrArg Fin.val h)
        exact (nsum_congr _ (fun _ => 0) (fun k => ite_eq_right (hc k))).trans
          (nsum_zero n)
      rw [hh, Int.AxiomFree.CanonicalNat.zero_add]
    next =>
      change (Omega.Eq ((Omega.Nat.add (nsum (fun k : Fin n => (Omega.ite ((Omega.Eq (k.castSucc)
          (j.castSucc))) (v) (0)))) (((Omega.ite ((Omega.Eq (Fin.last n) (j.castSucc))) (v) (0))))
          )) (v))
      have hn : (Omega.Ne (Fin.last n) (j.castSucc)) :=
        fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h.symm)
      rw [ite_eq_right hn, Int.AxiomFree.CanonicalNat.add_zero]
      have hh : (Omega.Eq (nsum (fun k : Fin n => (Omega.ite ((Omega.Eq (k.castSucc) (j.castSucc))
          ) (v) (0)))) (nsum (fun k : Fin n => (Omega.ite ((Omega.Eq (k) (j))) (v) (0))))) := by
        apply nsum_congr
        intro k
        refine (Omega.dite ((Omega.Eq (k) (j))) (fun h => ?_) (fun h => ?_))
        next =>
          cases h
          rw [ite_eq_left rfl, ite_eq_left rfl]
        next =>
          have hc : (Omega.Ne (k.castSucc) (j.castSucc)) :=
            fun hc => h (Fin.ext (congrArg (fun x : Fin ((Omega.Nat.add (n) (1))) => x.val) hc))
          rw [ite_eq_right hc, ite_eq_right h]
      rw [hh, ih]

/-- Reflexivity contributes exactly one diagonal coordinate in each row. -/
theorem basis_row_split {n : Nat} (P : FinitePoset n) (i : Fin n) :
    (Omega.Eq (nsum (fun j => (P.le i j).toNat)) ((Omega.Nat.add (1) (nsum (fun j => (Omega.ite
        ((Omega.Ne (i) (j))) ((P.le i j).toNat) (0))))))) := by
  have entry : ∀ j, (Omega.Eq ((P.le i j).toNat) ((Omega.Nat.add (((Omega.ite ((Omega.Eq (j) (i)))
      (1) (0)))) (((Omega.ite ((Omega.Ne (i) (j))) ((P.le i j).toNat) (0))))))) := by
    intro j
    refine (Omega.dite ((Omega.Eq (i) (j))) (fun h => ?_) (fun h => ?_))
    next =>
      cases h
      rw [P.refl i, ite_eq_left rfl, ite_eq_right (fun h => h rfl)]
      rfl
    next =>
      rw [ite_eq_right (fun he => h he.symm), ite_eq_left h, Int.AxiomFree.CanonicalNat.zero_add]
  rw [nsum_congr _ _ entry, nsum_add, nsum_single]

/-- Exact diagonal-plus-radical dimension decomposition of every finite poset. -/
theorem basisCount_eq_size_add_strict {n : Nat} (P : FinitePoset n) :
    (Omega.Eq (basisCount P) ((Omega.Nat.add (n) (strictCount P)))) := by
  unfold basisCount strictCount
  rw [nsum_congr _ _ (basis_row_split P), nsum_add, nsum_one]

/-- The strict-coordinate count is positive exactly when a strict arrow exists. -/
theorem strictCount_positive_iff {n : Nat} (P : FinitePoset n) :
    (Omega.Iff ((Omega.Nat.lt (0) (strictCount P))) ((Omega.Exists (fun i => (Omega.Exists (fun j
        => strict P i j)))))) := by
  constructor
  next =>
    intro h
    obtain ⟨i, hi⟩ := exists_pos_of_nsum_pos _ h
    obtain ⟨j, hj⟩ := exists_pos_of_nsum_pos _ hi
    refine (Omega.dite ((Omega.Eq (i) (j))) (fun he => ?_) (fun he => ?_))
    next =>
      have hn : (Omega.Not ((Omega.Ne (i) (j)))) := fun hn => hn he
      rw [ite_eq_right hn] at hj
      exact False.elim (Nat.lt_irrefl 0 hj)
    next =>
      rw [ite_eq_left he] at hj
      have ha : (Omega.Eq (P.le i j) (Omega.Bool.true)) := by
        cases hp : P.le i j with
        | false =>
          rw [hp] at hj
          exact False.elim (Nat.lt_irrefl 0 hj)
        | true => rfl
      exact ⟨i, j, ha, he⟩
  next =>
    intro h
    obtain ⟨i, j, hij, hne⟩ := h
    apply nsum_pos_of_exists
    refine ⟨i, nsum_pos_of_exists _ ⟨j, ?_⟩⟩
    rw [ite_eq_left hne, hij]
    exact Nat.zero_lt_succ 0

/-- Unconditional strict flattening-rank jump exactly detects strict causality. -/
theorem dimension_jump {n : Nat} (P : FinitePoset n) :
    (Omega.Iff ((Omega.Nat.lt (n) (basisCount P))) ((Omega.Exists (fun i => (Omega.Exists (fun j
        => strict P i j)))))) := by
  rw [basisCount_eq_size_add_strict]
  constructor
  next =>
    intro h
    apply (strictCount_positive_iff P).mp
    exact Nat.lt_of_add_lt_add_left (n := n) h
  next =>
    intro h
    exact Nat.add_lt_add_left ((strictCount_positive_iff P).mpr h) n

/-- The actual coordinate type of incidence-algebra matrix units. -/
def SupportedCoordinate {n : Nat} (P : FinitePoset n) :=
  (Omega.Subtype (fun (ij : (Omega.Prod (Fin n) (Fin n))) => (Omega.Eq (P.le ij.1 ij.2)
      (Omega.Bool.true))))

/-- Arbitrary-coefficient arrays supported on the causal relation. -/
structure SupportedArray {n : Nat} (P : FinitePoset n) (R : Type) (zero : R) where
  entry : Fin n → Fin n → R
  support : ∀ i j, (Omega.Eq (P.le i j) (Omega.Bool.false)) → (Omega.Eq (entry i j) (zero))

/-- Flattening records precisely the coefficients at supported matrix units. -/
def flatten {n : Nat} {P : FinitePoset n} {R : Type} {zero : R}
    (A : SupportedArray P R zero) (c : SupportedCoordinate P) : R :=
  A.entry c.val.1 c.val.2

/-- Filling the supported coordinates gives an exact inverse to flattening. -/
def unflatten {n : Nat} {P : FinitePoset n} {R : Type} (zero : R)
    (coefficients : SupportedCoordinate P → R) : SupportedArray P R zero where
  entry i j := (Omega.dite ((Omega.Eq (P.le i j) (Omega.Bool.true))) (fun h => coefficients
      ⟨(Omega.Prod.mk (i) (j)), h⟩) (fun _ => zero))
  support i j h := by
    have hn : (Omega.Not ((Omega.Eq (P.le i j) (Omega.Bool.true)))) := fun ht => Bool.noConfusion
        (h.symm.trans ht)
    exact dite_eq_right hn

/-- Every arbitrary coefficient list on supported coordinates is realizable. -/
theorem flatten_unflatten {n : Nat} {P : FinitePoset n} {R : Type} (zero : R)
    (coefficients : SupportedCoordinate P → R) (c : SupportedCoordinate P) :
    (Omega.Eq (flatten (unflatten zero coefficients) c) (coefficients c)) := by
  unfold flatten unflatten
  exact dite_eq_left c.property

/-- Filling flattened coefficients recovers each entry, including unsupported zeros. -/
theorem unflatten_flatten {n : Nat} {P : FinitePoset n} {R : Type} (zero : R)
    (A : SupportedArray P R zero) (i j : Fin n) :
    (Omega.Eq ((unflatten zero (flatten A)).entry i j) (A.entry i j)) := by
  change (Omega.Eq (((Omega.dite ((Omega.Eq (P.le i j) (Omega.Bool.true))) (fun h => flatten A
      ⟨(Omega.Prod.mk (i) (j)), h⟩) (fun _ => zero)))) (A.entry i j))
  refine (Omega.dite ((Omega.Eq (P.le i j) (Omega.Bool.true))) (fun ht => ?_) (fun ht => ?_))
  next =>
    exact dite_eq_left ht
  next =>
    have hf : (Omega.Eq (P.le i j) (Omega.Bool.false)) := by
      cases hp : P.le i j with
      | false => rfl
      | true => exact False.elim (ht hp)
    rw [dite_eq_right ht]
    exact (A.support i j hf).symm

/-- A single supported coordinate is an independent matrix unit over every type. -/
def coordinateUnit {n : Nat} {P : FinitePoset n} {R : Type}
    (zero one : R) (c : SupportedCoordinate P) : SupportedCoordinate P → R :=
  fun d => (Omega.ite ((Omega.Eq (c.val) (d.val))) (one) (zero))

/-- Coordinate matrix units attain their distinguished coefficient on the diagonal. -/
theorem coordinateUnit_self {n : Nat} {P : FinitePoset n} {R : Type}
    (zero one : R) (c : SupportedCoordinate P) : (Omega.Eq (coordinateUnit zero one c c) (one)) :=
  ite_eq_left rfl

/-- Distinct matrix coordinates can be separated over every nontrivial coefficient type. -/
theorem coordinateUnit_separates {n : Nat} {P : FinitePoset n} {R : Type}
    (zero one : R) (nontrivial : (Omega.Ne (one) (zero))) (c d : SupportedCoordinate P)
    (distinct : (Omega.Ne (c.val) (d.val))) :
    (Omega.Ne (coordinateUnit zero one c c) (coordinateUnit zero one c d)) := by
  rw [coordinateUnit_self]
  change (Omega.Ne (one) (((Omega.ite ((Omega.Eq (c.val) (d.val))) (one) (zero)))))
  rw [ite_eq_right distinct]
  exact nontrivial

/-- UT₃ has exactly six supported matrix units. -/
theorem chain3_dimension : (Omega.Eq (basisCount chain3) (6)) := rfl

/-- The causal diamond has exactly nine supported matrix units. -/
theorem diamond4_dimension : (Omega.Eq (basisCount diamond4) (9)) := rfl

/-- The three-event fork has exactly five supported matrix units. -/
theorem fork3_dimension : (Omega.Eq (basisCount fork3) (5)) := rfl

/-- The three-event collider also has exactly five supported matrix units. -/
theorem collider3_dimension : (Omega.Eq (basisCount collider3) (5)) := rfl

/-- A graded height function on the diamond. -/
def diamondHeight (i : Fin 4) : Nat :=
  (Omega.ite ((Omega.Eq (i.val) (0))) (0) ((Omega.ite ((Omega.Eq (i.val) (3))) (2) (1))))

/-- A graded height function on the fork. -/
def forkHeight (i : Fin 3) : Nat := (Omega.ite ((Omega.Eq (i.val) (0))) (0) (1))

/-- A graded height function on the collider. -/
def colliderHeight (i : Fin 3) : Nat := (Omega.ite ((Omega.Eq (i.val) (0))) (1) (0))

/-- Diamond heights strictly increase on strict causal arrows. -/
theorem diamond_strict_height : ∀ i j, strict diamond4 i j →
    (Omega.Nat.lt (diamondHeight i) (diamondHeight j)) := by
      unfold strict; exact Omega.of_decide_eq_true Omega.rfl

/-- Fork heights strictly increase on strict causal arrows. -/
theorem fork_strict_height : ∀ i j, strict fork3 i j →
    (Omega.Nat.lt (forkHeight i) (forkHeight j)) := by
      unfold strict; exact Omega.of_decide_eq_true Omega.rfl

/-- Collider heights strictly increase on strict causal arrows. -/
theorem collider_strict_height : ∀ i j, strict collider3 i j →
    (Omega.Nat.lt (colliderHeight i) (colliderHeight j)) := by
      unfold strict; exact Omega.of_decide_eq_true Omega.rfl

/-- A pointwise strictly increasing natural height bounds every strict chain. -/
theorem chain_height_growth {n m : Nat} (P : FinitePoset n)
    (height : Fin n → Nat)
    (increases : ∀ i j, strict P i j → (Omega.Nat.lt (height i) (height j)))
    {i j : Fin n} (h : Chain P m i j) : (Omega.Nat.le ((Omega.Nat.add (height i) (m))) (height j))
        := by
  induction h with
  | nil i => exact Nat.le_refl _
  | @cons i k j m hik _ ih =>
    have hs : (Omega.Nat.le ((Omega.Nat.add (height i) (1))) (height k)) := increases i k hik
    have sum : Nat.le (Nat.add (Nat.add (height i) 1) m) (height j) :=
      Nat.le_trans (Nat.add_le_add_right hs m) ih
    rw [Int.AxiomFree.CanonicalNat.add_assoc, Int.AxiomFree.CanonicalNat.add_comm 1 m] at sum
    exact sum

/-- The diamond's height is at most two. -/
theorem diamond_height_bound : ∀ i, (Omega.Nat.le (diamondHeight i) (2)) := by
  exact Omega.of_decide_eq_true Omega.rfl

/-- The fork's height is at most one. -/
theorem fork_height_bound : ∀ i, (Omega.Nat.le (forkHeight i) (1)) := by
  exact Omega.of_decide_eq_true Omega.rfl

/-- The collider's height is at most one. -/
theorem collider_height_bound : ∀ i, (Omega.Nat.le (colliderHeight i) (1)) := by
  exact Omega.of_decide_eq_true Omega.rfl

/-- Three strict arrows are impossible in the four-event diamond. -/
theorem no_chain_three_diamond (i j : Fin 4) : (Omega.Not (Chain diamond4 3 i j)) := by
  intro h
  have growth := chain_height_growth diamond4 diamondHeight diamond_strict_height h
  have low : (Omega.Nat.le (3) (diamondHeight j)) := Nat.le_trans (Nat.le_add_left 3 _) growth
  exact Nat.not_succ_le_self 2 (Nat.le_trans low (diamond_height_bound j))

/-- Two strict arrows are impossible in the fork. -/
theorem no_chain_two_fork (i j : Fin 3) : (Omega.Not (Chain fork3 2 i j)) := by
  intro h
  have growth := chain_height_growth fork3 forkHeight fork_strict_height h
  have low : (Omega.Nat.le (2) (forkHeight j)) := Nat.le_trans (Nat.le_add_left 2 _) growth
  exact Nat.not_succ_le_self 1 (Nat.le_trans low (fork_height_bound j))

/-- Two strict arrows are impossible in the collider. -/
theorem no_chain_two_collider (i j : Fin 3) : (Omega.Not (Chain collider3 2 i j)) := by
  intro h
  have growth := chain_height_growth collider3 colliderHeight collider_strict_height h
  have low : (Omega.Nat.le (2) (colliderHeight j)) := Nat.le_trans (Nat.le_add_left 2 _) growth
  exact Nat.not_succ_le_self 1 (Nat.le_trans low (collider_height_bound j))

/-- Three strict arrows are impossible in the three-event total order. -/
theorem no_chain_three_chain3 (i j : Fin 3) : (Omega.Not (Chain chain3 3 i j)) :=
  no_chain_size chain3 i j

end Omega.CausalExamples
