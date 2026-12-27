/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.Finite.Orbit
public import OmegaMath.Data.Finite.Product
public import OmegaMath.Geometry.FiniteGeometry.Subspace

/-!
Omega original.

Counting vectors of `K ^ d` over a division ring `K` with `q` elements: every nonzero subspace has
a number of vectors divisible by `q`, and two vectors never span a space with three or more
coordinates.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteGeometry

open Omega Omega.FiniteCount Omega.Arithmetic

variable {A : Type u} {relation : A → A → Prop} {R : RingOps A relation} {d q : Nat}

/-- The comparison of scalars is an equivalence relation. -/
theorem scalarEquivalence (law : R.Laws) : Equivalence R.eqv := ⟨law.refl, law.symm, law.trans⟩

/-- A finite division ring has at least two elements. -/
theorem one_lt_card (law : R.Laws) (div : R.IsDivision) (hK : HasCard R.eqv q) :
    Nat.lt Nat.zero.succ q :=
  HasCount.lt_of_imp (scalarEquivalence law)
    (hasCount_one (P := fun a => R.eqv a R.zero) R.zero (law.refl _) (fun _ e => e)) hK
    (fun _ _ => True.intro) (fun _ _ e z => law.symm_trans e z) (b := R.one) True.intro div.left

/-- The number of vectors with `d` coordinates over `q` scalars is `q ^ d`. -/
theorem hasCard_vectors (law : R.Laws) (hK : HasNumbering R.eqv q) (d : Nat) :
    HasCard (VecEq (d := d) R) (Nat.pow q d) :=
  (HasNumbering.functions (scalarEquivalence law) hK d).hasCard (vecEquivalence law)

/-- Two vectors over a numbered ring are equal or not. -/
theorem vecEq_or_not (law : R.Laws) (hK : HasNumbering R.eqv q) (v w : Vec A d) :
    Or (VecEq R v w) (Not (VecEq R v w)) :=
  HasCount.rel_or_not (vecEquivalence law) (hasCard_vectors law hK d) True.intro True.intro

/-- A nonzero vector has a nonzero coordinate. -/
theorem exists_coordinate (law : R.Laws) (hK : HasNumbering R.eqv q) {w : Vec A d}
    (nonzero : Not (VecEq R w (zero R))) : Exists fun i => Not (R.eqv (w i) R.zero) :=
  match HasCount.exists_or_forall eqEquivalence (hasCard_index d)
      (Q := fun i => Not (R.eqv (w i) R.zero)) (S := fun i => R.eqv (w i) R.zero)
      (fun _ _ e p => Eq.subst (motive := fun i => R.eqv (w i) R.zero) e p)
      (fun i _ => match (HasNumbering.tested (scalarEquivalence law) hK R.zero).or_not (w i) with
        | .inl z => .inr z
        | .inr n => .inl n) with
  | .inl ⟨i, _, n⟩ => ⟨i, n⟩
  | .inr all => False.elim (nonzero (fun i => all i True.intro))

/-- A subspace has a nonzero vector, or zero is its only vector. -/
theorem nonzero_or_zero (law : R.Laws) (hK : HasNumbering R.eqv q) (U : Subspace R d) :
    Or (Exists fun v => And (U.Has v) (Not (VecEq R v (zero R))))
      (∀ v, U.Has v → VecEq R v (zero R)) :=
  have hV := vecEquivalence (d := d) law
  match HasCount.exists_or_forall hV (hasCard_vectors law hK d)
      (Q := fun v => And (U.Has v) (Not (VecEq R v (zero R))))
      (S := fun v => U.Has v → VecEq R v (zero R))
      (fun _ _ e h u => hV.trans (hV.symm e) (h (Subspace.has_congr (hV.symm e) u)))
      (fun v _ => match U.has_or_not v, vecEq_or_not law hK v (zero R) with
        | .inr n, _ => .inr (fun h => False.elim (n h))
        | _, .inl z => .inr (fun _ => z)
        | .inl h, .inr n => .inl ⟨h, n⟩) with
  | .inl ⟨v, _, h⟩ => .inl ⟨v, h⟩
  | .inr all => .inr (fun v => all v True.intro)

/-- Different scalars give different multiples of a nonzero vector. -/
theorem smul_injective (law : R.Laws) (div : R.IsDivision) (hK : HasNumbering R.eqv q)
    {w : Vec A d} (nonzero : Not (VecEq R w (zero R))) {a b : A}
    (e : VecEq R (smul R a w) (smul R b w)) : R.eqv a b :=
  let ⟨i, n⟩ := exists_coordinate law hK nonzero
  div.cancel_right law n (e i)

/-- **Every nonzero subspace has a number of vectors divisible by the number of scalars.** This is
stated for any closed predicate that holds of a nonzero vector and has a count. -/
theorem dvd_count (law : R.Laws) (div : R.IsDivision) (hK : HasNumbering R.eqv q)
    {P : Vec A d → Prop} (linear : IsLinear R P) {w : Vec A d} (hw : P w)
    (nonzero : Not (VecEq R w (zero R))) {n : Nat} (h : HasCount (VecEq R) P n) :
    Arithmetic.Dvd q n :=
  let ⟨respects, _, sums, multiples⟩ := linear
  have hV := vecEquivalence (d := d) law
  have hcard : HasCard R.eqv q := hK.hasCard (scalarEquivalence law)
  HasCount.dvd_of_classes (K := fun x y => Exists fun a => VecEq R y (add R x (smul R a w))) hV
    respects
    (fun _ _ e => ⟨R.zero, fun i => law.symm (law.trans
      (law.add_congr (e i) (law.zero_mul (w i))) (law.add_zero _))⟩)
    (fun x _ _ _ ⟨a, e⟩ => ⟨R.neg a, fun i => law.symm (law.trans
      (law.add_congr (e i) (law.neg_mul a (w i))) (law.add_sub_cancel (x i) _))⟩)
    (fun x _ _ _ _ _ ⟨a, e⟩ ⟨b, g⟩ => ⟨R.add a b, fun i => law.trans (g i)
      (law.trans (law.add_right (e i) _) (law.trans (law.add_assoc (x i) _ _)
        (law.add_left (x i) (law.symm (law.add_mul a b (w i))))))⟩)
    (fun x y _ _ => match HasCount.exists_or_forall (scalarEquivalence law) hcard
        (Q := fun a => VecEq R y (add R x (smul R a w)))
        (S := fun a => Not (VecEq R y (add R x (smul R a w))))
        (fun _ _ e no g => no (fun i => law.trans (g i)
          (law.add_left (x i) (law.mul_right (law.symm e) (w i)))))
        (fun _ _ => vecEq_or_not law hK _ _) with
      | .inl ⟨a, _, e⟩ => .inl ⟨a, e⟩
      | .inr no => .inr (fun ⟨a, e⟩ => no a True.intro e))
    h
    (fun x hx => ⟨Nat.zero.succ, Eq.subst (motive := HasCount (VecEq R) _) (Nat.mul_one q).symm
      (HasCount.image hV hcard (fun a => add R x (smul R a w))
        (fun a _ => ⟨sums _ _ hx (multiples a w hw), a, hV.refl _⟩)
        (fun _ _ _ _ e i => law.add_left (x i) (law.mul_right e (w i)))
        (fun _ _ _ _ e => smul_injective law div hK nonzero (fun i => law.add_left_cancel (e i)))
        (fun _ ⟨_, a, e⟩ => ⟨a, True.intro, e⟩))⟩)

/-- **Two vectors do not span a space with three or more coordinates**: over a finite division ring
some vector is not a combination of them. -/
theorem exists_not_combination (law : R.Laws) (div : R.IsDivision) (hK : HasNumbering R.eqv q)
    (three : Nat.le Nat.zero.succ.succ.succ d) (u w : Vec A d) :
    Exists fun v : Vec A d => Not (Exists fun a => Exists fun b =>
      VecEq R v (Subspace.combine R u w a b)) :=
  let ⟨U, hU⟩ := Subspace.exists_span_pair law hK u w
  have hS := scalarEquivalence law
  have hcard : HasCard R.eqv q := hK.hasCard hS
  match HasCount.exists_or_forall (vecEquivalence law) (hasCard_vectors law hK d)
      (Q := fun v => Not (U.Has v)) (S := U.Has) U.linear.left
      (fun v _ => match U.has_or_not v with
        | .inl h => .inr h
        | .inr n => .inl n) with
  | .inl ⟨v, _, n⟩ => ⟨v, fun h => n ((hU v).mpr h)⟩
  | .inr all =>
    have few : Nat.le (Nat.pow q d) (Nat.mul q q) :=
      le_of_matching (bothEquivalence hS hS)
        (fun v p => VecEq R v (Subspace.combine R u w p.fst p.snd))
        (fun v _ => let ⟨a, b, e⟩ := (hU v).mp (all v True.intro); ⟨⟨a, b⟩, True.intro, e⟩)
        (fun _ _ _ _ _ _ e g r i => law.trans (e i) (law.trans
          (law.add_congr (law.mul_right r.left (u i)) (law.mul_right r.right (w i)))
          (law.symm (g i))))
        (hasCard_vectors law hK d) (HasCount.atMost (HasCard.prod hS hS hcard hcard))
    have many : Nat.lt (Nat.pow q Nat.zero.succ.succ) (Nat.pow q d) :=
      (Nat.pow_lt_pow_iff_right (one_lt_card law div hcard)).mpr three
    False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le many
      (Eq.subst (motive := fun t => Nat.le (Nat.pow q d) (Nat.mul t q)) (Nat.one_mul q).symm few)))

end Omega.FiniteGeometry
