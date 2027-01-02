/-
Copyright (c) 2027 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from the verified Ouroboros zero-axiom core (Lean 4.35.0).
-/
module
prelude
public import OmegaInit.RCases
public import OmegaMath.Data.Int.AxiomFree
public import OmegaMath.Data.FiniteSums
public import OmegaMath.Order.FiniteChains
public import OmegaMath.Order.CausalExamples

noncomputable section
@[expose] public section

-- Constructor proposition equalities would introduce propositional extensionality.
set_option genInjectivity false
set_option warningAsError true

/-!
Integer incidence algebras without function or proposition extensionality.
Algebra laws use pointwise equality, the appropriate zero-axiom ring congruence.
The quotient is presented by its explicit congruence and diagonal normal forms;
no axiomatic quotient constructor is needed.
-/
namespace Omega.CausalPosetAlgebra
open FiniteSums FiniteChains

abbrev Matrix (n : Nat) := Fin n → Fin n → Int

noncomputable def Supported {n} (P : FinitePoset n) (A : Matrix n) : Prop :=
  ∀ i j, (Omega.Ne (P.le i j) (Omega.Bool.true)) → (Omega.Eq (A i j) (0))

noncomputable def Radical {n} (P : FinitePoset n) (A : Matrix n) : Prop :=
  (Omega.And (Supported P A) (∀ i, (Omega.Eq (A i i) (0))))

structure Incidence {n : Nat} (P : FinitePoset n) where
  coeff : Matrix n
  supported : Supported P coeff

noncomputable def MatrixEq {n} (A B : Matrix n) : Prop := ∀ i j, (Omega.Eq (A i j) (B i j))

noncomputable def zero {n} : Matrix n := fun _ _ => 0
noncomputable def add {n} (A B : Matrix n) : Matrix n := fun i j => (Omega.Int.add (A i j) (B i j))
noncomputable def neg {n} (A : Matrix n) : Matrix n := fun i j => (Omega.Int.neg ((A i j)))
noncomputable def delta {n} : Matrix n := fun i j => (Omega.ite ((Omega.Eq (i) (j))) (1) (0))
noncomputable def mul {n} (A B : Matrix n) : Matrix n := fun i j => isum (fun k => (Omega.Int.mul
    (A i k) (B k j)))
noncomputable def diag {n} (A : Matrix n) : Fin n → Int := fun i => A i i

theorem zero_supported {n} (P : FinitePoset n) : Supported P zero := fun _ _ _ => rfl

theorem delta_supported {n} (P : FinitePoset n) : Supported P delta := by
  intro i j hij
  have hne : (Omega.Ne (i) (j)) := fun e => hij (e ▸ P.refl i)
  exact ite_eq_right hne

theorem radical_strict_support {n} (P : FinitePoset n) (A : Matrix n)
    (h : Radical P A) (i j) (hs : (Omega.Not (strict P i j))) : (Omega.Eq (A i j) (0)) := by
  refine (Omega.dite ((Omega.Eq (i) (j))) (fun he => ?_) (fun he => ?_))
  next =>
    exact he ▸ h.2 i
  next =>
    exact h.1 i j (fun hp => hs ⟨hp, he⟩)

theorem radical_iff_strict_support {n} (P : FinitePoset n) (A : Matrix n) :
    (Omega.Iff (Radical P A) (∀ i j, (Omega.Not (strict P i j)) → (Omega.Eq (A i j) (0)))) := by
  constructor
  next =>
    exact radical_strict_support P A
  next =>
    intro h
    exact ⟨fun i j hp => h i j (fun hs => hp hs.1),
      fun i => h i i (fun hs => hs.2 rfl)⟩

theorem mul_supported {n} (P : FinitePoset n) (A B : Matrix n)
    (ha : Supported P A) (hb : Supported P B) : Supported P (mul A B) := by
  intro i j hij
  have calcStep0 : Omega.Eq (mul A B i j) (isum (fun _ : Fin n => 0)) := by
    apply isum_congr
    intro k
    refine (Omega.dite ((Omega.Eq (P.le i k) (Omega.Bool.true))) (fun hik => ?_) (fun hik => ?_))
    next =>
      rw [hb k j (fun hkj => hij (P.trans hik hkj)), Int.AxiomFree.mul_zero]
    next =>
      rw [ha i k hik, Int.AxiomFree.zero_mul]
  have calcStep1 : Omega.Eq (isum (fun _ : Fin n => 0)) (0) := isum_zero n

  exact calcStep0.trans (calcStep1)
theorem mul_diagonal {n} (P : FinitePoset n) (A B : Matrix n)
    (ha : Supported P A) (hb : Supported P B) (i : Fin n) :
    (Omega.Eq (diag (mul A B) i) ((Omega.Int.mul (diag A i) (diag B i)))) := by
  change (Omega.Eq (isum (fun k => (Omega.Int.mul (A i k) (B k i)))) ((Omega.Int.mul (A i i) (B i
      i))))
  have calcStep0 : Omega.Eq (isum (fun k => (Omega.Int.mul (A i k) (B k i)))) (isum (fun k =>
      (Omega.ite ((Omega.Eq (k) (i))) ((Omega.Int.mul (A i i) (B i i))) (0)))) := by
    apply isum_congr
    intro k
    refine (Omega.dite ((Omega.Eq (k) (i))) (fun he => ?_) (fun he => ?_))
    next =>
      subst k; rw [ite_eq_left rfl]
    next =>
      rw [ite_eq_right he]
      refine (Omega.dite ((Omega.Eq (P.le i k) (Omega.Bool.true))) (fun hik => ?_) (fun hik => ?_))
      next =>
        rw [hb k i (fun hki => he (P.antisymm hki hik)), Int.AxiomFree.mul_zero]
      next =>
        rw [ha i k hik, Int.AxiomFree.zero_mul]
  have calcStep1 : Omega.Eq (isum (fun k => (Omega.ite ((Omega.Eq (k) (i))) ((Omega.Int.mul (A i
      i) (B i i))) (0)))) ((Omega.Int.mul (A i i) (B i i))) := isum_single i _

  exact calcStep0.trans (calcStep1)
theorem radical_mul_left {n} (P : FinitePoset n) (A B : Matrix n)
    (ha : Supported P A) (hb : Radical P B) : Radical P (mul A B) := by
  refine ⟨mul_supported P A B ha hb.1, ?_⟩
  intro i
  exact (mul_diagonal P A B ha hb.1 i).trans
    ((congrArg (fun v => (Omega.Int.mul (A i i) (v))) (hb.2 i)).trans (Int.AxiomFree.mul_zero _))

theorem radical_mul_right {n} (P : FinitePoset n) (A B : Matrix n)
    (ha : Radical P A) (hb : Supported P B) : Radical P (mul A B) := by
  refine ⟨mul_supported P A B ha.1 hb, ?_⟩
  intro i
  exact (mul_diagonal P A B ha.1 hb i).trans
    ((congrArg (fun v => (Omega.Int.mul (v) (B i i))) (ha.2 i)).trans (Int.AxiomFree.zero_mul _))

theorem diag_kernel {n} (P : FinitePoset n) (A : Matrix n) (ha : Supported P A) :
    (Omega.Iff ((∀ i, (Omega.Eq (diag A i) (0)))) (Radical P A)) :=
  ⟨fun h => ⟨ha,h⟩, fun h => h.2⟩

noncomputable def diagonalLift {n} (v : Fin n → Int) : Matrix n :=
  fun i j => (Omega.ite ((Omega.Eq (i) (j))) (v i) (0))

theorem diagonalLift_supported {n} (P : FinitePoset n) (v : Fin n → Int) :
    Supported P (diagonalLift v) := by
  intro i j hij
  exact ite_eq_right (fun (he : (Omega.Eq (i) (j))) => hij (he ▸ P.refl i))

theorem diag_surjective {n} (P : FinitePoset n) (v : Fin n → Int) :
    (Omega.Exists (fun (A : Incidence P) => ∀ i, (Omega.Eq (diag A.coeff i) (v i)))) := by
  refine ⟨⟨diagonalLift v, diagonalLift_supported P v⟩, ?_⟩
  intro i
  exact ite_eq_left rfl

theorem diag_add {n} (A B : Matrix n) (i : Fin n) :
    (Omega.Eq (diag (add A B) i) ((Omega.Int.add (diag A i) (diag B i)))) := rfl

theorem diag_neg {n} (A : Matrix n) (i : Fin n) :
    (Omega.Eq (diag (neg A) i) ((Omega.Int.neg ((diag A i))))) := rfl

theorem diag_unit {n} (i : Fin n) : (Omega.Eq (diag delta i) (1)) := ite_eq_left rfl

/-- A quotient congruence represented by explicit diagonal normal forms. -/
noncomputable def SameDiagonal {n} (A B : Matrix n) : Prop := ∀ i, (Omega.Eq (diag A i) (diag B i))

theorem diagonal_normal_form {n} (A : Matrix n) :
    SameDiagonal A (diagonalLift (diag A)) := by
  intro i
  exact (ite_eq_left rfl).symm

theorem quotient_normal_form_unique {n} (v w : Fin n → Int) :
    (Omega.Iff (SameDiagonal (diagonalLift v) (diagonalLift w)) (∀ i, (Omega.Eq (v i) (w i)))) := by
  constructor
  next =>
    intro h i
    exact (ite_eq_left rfl).symm.trans ((h i).trans (ite_eq_left rfl))
  next =>
    intro h i
    exact (ite_eq_left rfl).trans ((h i).trans (ite_eq_left rfl).symm)

theorem mul_assoc {n} (A B C : Matrix n) :
    MatrixEq (mul (mul A B) C) (mul A (mul B C)) := by
  intro i j
  change (Omega.Eq (isum (fun k => (Omega.Int.mul (isum (fun l => (Omega.Int.mul (A i l) (B l k)))
      ) (C k j)))) (isum (fun l => (Omega.Int.mul (A i l) (isum (fun k => (Omega.Int.mul (B l k)
      (C k j))))))))
  have calcStep0 : Omega.Eq (isum (fun k => (Omega.Int.mul (isum (fun l => (Omega.Int.mul (A i l)
      (B l k)))) (C k j)))) (isum (fun k => isum (fun l => (Omega.Int.mul (((Omega.Int.mul (A i l)
      (B l k)))) (C k j))))) := by
    apply isum_congr
    intro k
    exact (isum_mul_right _ _).symm
  have calcStep1 : Omega.Eq (isum (fun k => isum (fun l => (Omega.Int.mul (((Omega.Int.mul (A i l)
      (B l k)))) (C k j))))) (isum (fun l => isum (fun k => (Omega.Int.mul (((Omega.Int.mul (A i
      l) (B l k)))) (C k j))))) := isum_swap _
  have calcStep2 : Omega.Eq (isum (fun l => isum (fun k => (Omega.Int.mul (((Omega.Int.mul (A i l)
      (B l k)))) (C k j))))) (isum (fun l => isum (fun k => (Omega.Int.mul (A i l)
      (((Omega.Int.mul (B l k) (C k j)))))))) := by
    apply isum_congr
    intro l
    apply isum_congr
    intro k
    exact Int.AxiomFree.mul_assoc _ _ _
  have calcStep3 : Omega.Eq (isum (fun l => isum (fun k => (Omega.Int.mul (A i l) (((Omega.Int.mul
      (B l k) (C k j)))))))) (isum (fun l => (Omega.Int.mul (A i l) (isum (fun k => (Omega.Int.mul
      (B l k) (C k j))))))) := by
    apply isum_congr
    intro l
    exact isum_mul_left _ _

  exact calcStep0.trans (calcStep1.trans (calcStep2.trans (calcStep3)))
theorem unit_mul {n} (A : Matrix n) : MatrixEq (mul delta A) A :=
  fun i j => isum_delta_left i (fun k => A k j)

theorem mul_unit {n} (A : Matrix n) : MatrixEq (mul A delta) A :=
  fun i j => isum_delta_right j (fun k => A i k)

theorem mul_add {n} (A B C : Matrix n) :
    MatrixEq (mul A (add B C)) (add (mul A B) (mul A C)) := by
  intro i j
  change (Omega.Eq (isum (fun k => (Omega.Int.mul (A i k) (((Omega.Int.add (B k j) (C k j)))))))
      (_))
  exact (isum_congr _ _ (fun k => Int.AxiomFree.mul_add _ _ _)).trans (isum_add _ _)

theorem add_mul {n} (A B C : Matrix n) :
    MatrixEq (mul (add A B) C) (add (mul A C) (mul B C)) := by
  intro i j
  change (Omega.Eq (isum (fun k => (Omega.Int.mul (((Omega.Int.add (A i k) (B i k)))) (C k j))))
      (_))
  exact (isum_congr _ _ (fun k => Int.AxiomFree.add_mul _ _ _)).trans (isum_add _ _)

theorem add_supported {n} (P : FinitePoset n) (A B : Matrix n)
    (ha : Supported P A) (hb : Supported P B) : Supported P (add A B) := by
  intro i j h
  change (Omega.Eq ((Omega.Int.add (A i j) (B i j))) (0))
  rw [ha i j h, hb i j h]
  rfl

theorem neg_supported {n} (P : FinitePoset n) (A : Matrix n)
    (ha : Supported P A) : Supported P (neg A) := by
  intro i j h
  change (Omega.Eq ((Omega.Int.neg ((A i j)))) (0))
  rw [ha i j h]
  rfl

theorem radical_add {n} (P : FinitePoset n) (A B : Matrix n)
    (ha : Radical P A) (hb : Radical P B) : Radical P (add A B) := by
  refine ⟨add_supported P A B ha.1 hb.1, ?_⟩
  intro i
  change (Omega.Eq ((Omega.Int.add (A i i) (B i i))) (0))
  rw [ha.2 i, hb.2 i]
  rfl

theorem radical_neg {n} (P : FinitePoset n) (A : Matrix n)
    (ha : Radical P A) : Radical P (neg A) := by
  refine ⟨neg_supported P A ha.1, ?_⟩
  intro i
  change (Omega.Eq ((Omega.Int.neg ((A i i)))) (0))
  rw [ha.2 i]
  rfl

theorem add_assoc {n} (A B C : Matrix n) :
    MatrixEq (add (add A B) C) (add A (add B C)) := fun _ _ => Int.AxiomFree.add_assoc _ _ _

theorem add_comm {n} (A B : Matrix n) :
    MatrixEq (add A B) (add B A) := fun _ _ => Int.AxiomFree.add_comm _ _

theorem zero_add {n} (A : Matrix n) : MatrixEq (add zero A) A :=
  fun _ _ => Int.AxiomFree.zero_add _

theorem neg_add {n} (A : Matrix n) : MatrixEq (add (neg A) A) zero :=
  fun _ _ => Int.AxiomFree.add_left_neg _

/-- The additive coset relation of the radical, with no quotient axioms. -/
noncomputable def SameCoset {n} (P : FinitePoset n) (A B : Matrix n) : Prop :=
  Radical P (add A (neg B))

theorem sameCoset_iff_sameDiagonal {n} (P : FinitePoset n) (A B : Matrix n)
    (ha : Supported P A) (hb : Supported P B) :
    (Omega.Iff (SameCoset P A B) (SameDiagonal A B)) := by
  constructor
  next =>
    intro h i
    have hh : (Omega.Eq ((Omega.Int.add (A i i) ((Omega.Int.neg ((B i i)))))) (0)) := h.2 i
    have hc := congrArg (fun v : Int => (Omega.Int.add (v) (B i i))) hh
    rw [Int.AxiomFree.add_assoc, Int.AxiomFree.add_left_neg, Int.AxiomFree.add_zero,
      Int.AxiomFree.zero_add] at hc
    exact hc
  next =>
    intro h
    refine ⟨add_supported P A (neg B) ha (neg_supported P B hb), ?_⟩
    intro i
    change (Omega.Eq ((Omega.Int.add (diag A i) ((Omega.Int.neg ((diag B i)))))) (0))
    rw [h i]
    exact Int.AxiomFree.add_right_neg _

theorem sameDiagonal_refl {n} (A : Matrix n) : SameDiagonal A A := fun _ => rfl

theorem sameDiagonal_symm {n} (A B : Matrix n) (h : SameDiagonal A B) :
    SameDiagonal B A := fun i => (h i).symm

theorem sameDiagonal_trans {n} (A B C : Matrix n)
    (hab : SameDiagonal A B) (hbc : SameDiagonal B C) : SameDiagonal A C :=
  fun i => (hab i).trans (hbc i)

theorem quotient_add_congr {n} (A A' B B' : Matrix n)
    (ha : SameDiagonal A A') (hb : SameDiagonal B B') :
    SameDiagonal (add A B) (add A' B') := by
  intro i
  change (Omega.Eq ((Omega.Int.add (diag A i) (diag B i))) ((Omega.Int.add (diag A' i) (diag B' i)
      )))
  rw [ha i, hb i]

theorem quotient_mul_congr {n} (P : FinitePoset n) (A A' B B' : Incidence P)
    (ha : SameDiagonal A.coeff A'.coeff) (hb : SameDiagonal B.coeff B'.coeff) :
    SameDiagonal (mul A.coeff B.coeff) (mul A'.coeff B'.coeff) := by
  intro i
  rw [mul_diagonal P _ _ A.supported B.supported,
    mul_diagonal P _ _ A'.supported B'.supported, ha i, hb i]

/-- The quotient is represented constructively by its unique diagonal coordinates. -/
abbrev DiagonalQuotient (n : Nat) := Fin n → Int

noncomputable def quotientMap {n} {P : FinitePoset n} (A : Incidence P) : DiagonalQuotient n :=
  diag A.coeff

noncomputable def quotientSection {n} (P : FinitePoset n) (v : DiagonalQuotient n) : Incidence P :=
  ⟨diagonalLift v, diagonalLift_supported P v⟩

theorem quotient_section_inverse {n} (P : FinitePoset n) (v : DiagonalQuotient n)
    (i : Fin n) : (Omega.Eq (quotientMap (quotientSection P v) i) (v i)) := ite_eq_left rfl

theorem quotient_inverse_mod_radical {n} (P : FinitePoset n) (A : Incidence P) :
    SameCoset P A.coeff (quotientSection P (quotientMap A)).coeff :=
  (sameCoset_iff_sameDiagonal P _ _ A.supported
    (quotientSection P (quotientMap A)).supported).mpr (diagonal_normal_form A.coeff)

/-- Every radical-invariant map factors through the diagonal normal form. -/
theorem quotient_universal_factorization {n} (P : FinitePoset n) {X : Type}
    (F : Incidence P → X)
    (invariant : ∀ A B, SameCoset P A.coeff B.coeff → (Omega.Eq (F A) (F B)))
    (A : Incidence P) :
    (Omega.Eq (F A) (F (quotientSection P (quotientMap A)))) :=
  invariant A _ (quotient_inverse_mod_radical P A)

/-- The actual carrier operations on the supported incidence matrices. -/
noncomputable def incidenceZero {n} (P : FinitePoset n) : Incidence P := ⟨zero, zero_supported P⟩
noncomputable def incidenceUnit {n} (P : FinitePoset n) : Incidence P := ⟨delta, delta_supported P⟩
noncomputable def incidenceAdd {n} {P : FinitePoset n} (A B : Incidence P) : Incidence P :=
  ⟨add A.coeff B.coeff, add_supported P _ _ A.supported B.supported⟩
noncomputable def incidenceNeg {n} {P : FinitePoset n} (A : Incidence P) : Incidence P :=
  ⟨neg A.coeff, neg_supported P _ A.supported⟩
noncomputable def incidenceMul {n} {P : FinitePoset n} (A B : Incidence P) : Incidence P :=
  ⟨mul A.coeff B.coeff, mul_supported P _ _ A.supported B.supported⟩

/-- Surjectivity, preservation of all ring operations, and exact kernel in one statement. -/
theorem diagonal_surjective_ring_hom_exact_kernel {n} (P : FinitePoset n) :
    (Omega.And ((∀ v : Fin n → Int, (Omega.Exists (fun (A : Incidence P) => ∀ i, (Omega.Eq
        (quotientMap A i) (v i)))))) ((Omega.And ((∀ A B : Incidence P, ∀ i,
      (Omega.Eq (quotientMap (incidenceAdd A B) i) ((Omega.Int.add (quotientMap A i) (quotientMap
          B i)))))) ((Omega.And ((∀ A B : Incidence P, ∀ i,
      (Omega.Eq (quotientMap (incidenceMul A B) i) ((Omega.Int.mul (quotientMap A i) (quotientMap
          B i)))))) ((Omega.And ((∀ A : Incidence P, ∀ i, (Omega.Eq (quotientMap (incidenceNeg A)
          i) ((Omega.Int.neg ((quotientMap A i))))))) ((Omega.And ((∀ i, (Omega.Eq (quotientMap
          (incidenceUnit P) i) (1)))) ((∀ A : Incidence P, (Omega.Iff ((∀ i, (Omega.Eq
          (quotientMap A i) (0)))) (Radical P A.coeff))))))))))))) := by
  exact ⟨diag_surjective P, fun _ _ _ => rfl,
    fun A B i => mul_diagonal P _ _ A.supported B.supported i,
    fun _ _ => rfl, diag_unit, fun A => diag_kernel P A.coeff A.supported⟩

/-- Products of arbitrary sequences of radical matrices, not merely powers of one matrix. -/
noncomputable def product {n} : List (Matrix n) → Matrix n
  | Omega.List.nil => delta
  | (Omega.List.cons (A) (rest)) => mul A (product rest)

theorem product_zero_without_chain {n} (P : FinitePoset n) (As : List (Matrix n))
    (hs : ∀ A, (Omega.Membership.mem (As) (A)) → Radical P A) (i j : Fin n)
    (hc : (Omega.Not (Chain P As.length i j))) : (Omega.Eq (product As i j) (0)) := by
  induction As generalizing i j with
  | nil =>
    exact ite_eq_right (fun (he : (Omega.Eq (i) (j))) => hc (he ▸ Chain.nil i))
  | cons A rest ih =>
    change (Omega.Eq (isum (fun k => (Omega.Int.mul (A i k) (product rest k j)))) (0))
    have calcStep0 : Omega.Eq (isum (fun k => (Omega.Int.mul (A i k) (product rest k j)))) (isum
        (fun _ : Fin n => 0)) := by
      apply isum_congr
      intro k
      letI : Decidable (strict P i k) :=
        inferInstanceAs (Decidable ((Omega.And ((Omega.Eq (P.le i k) (Omega.Bool.true)))
            ((Omega.Ne (i) (k))))))
      refine (Omega.dite (strict P i k) (fun hik => ?_) (fun hik => ?_))
      next =>
        have hn : (Omega.Not (Chain P rest.length k j)) := fun h => hc (Chain.cons hik h)
        rw [ih (fun B hb => hs B (.tail A hb)) k j hn, Int.AxiomFree.mul_zero]
      next =>
        rw [radical_strict_support P A (hs A (.head rest)) i k hik, Int.AxiomFree.zero_mul]
    have calcStep1 : Omega.Eq (isum (fun _ : Fin n => 0)) (0) := isum_zero n

    exact calcStep0.trans (calcStep1)
/-- J(P)^n=0, proved by the strict-chain bound for every finite partial order. -/
theorem radical_nilpotent {n} (P : FinitePoset n) (As : List (Matrix n))
    (hlen : (Omega.Eq (As.length) (n))) (hs : ∀ A, (Omega.Membership.mem (As) (A)) → Radical P A) :
    MatrixEq (product As) zero := by
  intro i j
  apply product_zero_without_chain P As hs i j
  rw [hlen]
  exact no_chain_size P i j

/-- Finite additive combinations of products, the constructive ideal-power presentation. -/
noncomputable def sumProducts {n} : List (List (Matrix n)) → Matrix n
  | Omega.List.nil => zero
  | (Omega.List.cons (word) (rest)) => add (product word) (sumProducts rest)

noncomputable def InRadicalPower {n} (P : FinitePoset n) (k : Nat) (A : Matrix n) : Prop :=
  (Omega.Exists (fun (words : List (List (Matrix n))) => (Omega.And ((∀ word,
      (Omega.Membership.mem (words) (word)) → (Omega.And ((Omega.Eq (word.length) (k))) (∀ B,
      (Omega.Membership.mem (word) (B)) → Radical P B)))) (MatrixEq A (sumProducts words)))))

/-- Every finite sum of n-fold radical products vanishes: the whole ideal power is zero. -/
theorem radical_ideal_power_nilpotent {n} (P : FinitePoset n) (A : Matrix n)
    (h : InRadicalPower P n A) : MatrixEq A zero := by
  obtain ⟨words, hw, heq⟩ := h
  have vanishes : MatrixEq (sumProducts words) zero := by
    clear heq
    induction words with
    | nil => intro _ _; rfl
    | cons word rest ih =>
      have hp := radical_nilpotent P word (hw word (.head rest)).1
        (hw word (.head rest)).2
      have hr := ih (fun w hm => hw w (.tail word hm))
      intro i j
      change (Omega.Eq ((Omega.Int.add (product word i j) (sumProducts rest i j))) (0))
      rw [hp i j, hr i j]
      rfl
  exact fun i j => (heq i j).trans (vanishes i j)

/-- Diagonal quotient coordinates have exactly n independent slots. -/
theorem quotient_dimension (n : Nat) : (Omega.Eq (nsum (fun _ : Fin n => 1)) (n)) := nsum_one n

/-- Coordinate dimension grows strictly exactly in the presence of a causal arrow. -/
theorem unconditional_dimension_jump {n} (P : FinitePoset n) :
    (Omega.Iff ((Omega.Nat.lt (n) (CausalExamples.basisCount P))) ((Omega.Exists (fun i =>
        (Omega.Exists (fun j => strict P i j)))))) :=
  CausalExamples.dimension_jump P

/-- Stronger height bounds yield the sharp small-example nilpotence bounds. -/
theorem radical_product_of_height_bound {n m} (P : FinitePoset n)
    (bound : ∀ i j, (Omega.Not (Chain P m i j))) (As : List (Matrix n))
    (hlen : (Omega.Eq (As.length) (m))) (hs : ∀ A, (Omega.Membership.mem (As) (A)) → Radical P A) :
    MatrixEq (product As) zero := by
  intro i j
  apply product_zero_without_chain P As hs i j
  rw [hlen]
  exact bound i j

theorem chain3_radical_cube (As : List (Matrix 3)) (hlen : (Omega.Eq (As.length) (3)))
    (hs : ∀ A, (Omega.Membership.mem (As) (A)) → Radical CausalExamples.chain3 A) :
    MatrixEq (product As) zero := radical_nilpotent _ As hlen hs

theorem diamond_radical_cube (As : List (Matrix 4)) (hlen : (Omega.Eq (As.length) (3)))
    (hs : ∀ A, (Omega.Membership.mem (As) (A)) → Radical CausalExamples.diamond4 A) :
    MatrixEq (product As) zero := radical_product_of_height_bound _
      CausalExamples.no_chain_three_diamond As hlen hs

theorem fork_radical_square (As : List (Matrix 3)) (hlen : (Omega.Eq (As.length) (2)))
    (hs : ∀ A, (Omega.Membership.mem (As) (A)) → Radical CausalExamples.fork3 A) :
    MatrixEq (product As) zero := radical_product_of_height_bound _
      CausalExamples.no_chain_two_fork As hlen hs

theorem collider_radical_square (As : List (Matrix 3)) (hlen : (Omega.Eq (As.length) (2)))
    (hs : ∀ A, (Omega.Membership.mem (As) (A)) → Radical CausalExamples.collider3 A) :
    MatrixEq (product As) zero := radical_product_of_height_bound _
      CausalExamples.no_chain_two_collider As hlen hs
end Omega.CausalPosetAlgebra
