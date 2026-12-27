/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Ring.AxisAffine.Basic
public import OmegaMath.Data.Finite.Functions

/-!
Omega original.

The number of idempotent axiswise affine maps over a finite ring. If zero and one are the only
idempotent scalars, a map that keeps `r` of `n` axes is a choice of these axes and of a value on
every other axis; the total is then `(1 + k) ^ n` for a ring with `k` elements, and this value of
the total characterizes the nontrivial rings with only these two idempotents.
-/

noncomputable section

@[expose] public section

namespace Omega

open FiniteCount

/-- The comparison of ring elements is an equivalence relation. -/
theorem RingOps.Laws.equivalence {A : Type u} {relation : A → A → Prop}
    {R : RingOps A relation} (law : R.Laws) : Equivalence R.eqv :=
  ⟨law.refl, law.symm, law.trans⟩

namespace AxisAffine

variable {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}

/-- The comparison of maps is an equivalence relation. -/
theorem sameEquivalence (law : R.Laws) : Equivalence (Same (ι := ι) R) :=
  ⟨same_refl law, same_symm law, same_trans law⟩

/-- A multiplier and a shift that make an idempotent map of one axis. -/
def IdempotentPair (R : RingOps A relation) (p : Prod A A) : Prop :=
  And (R.IsIdempotent p.fst) (R.eqv (R.mul p.fst p.snd) R.zero)

private abbrev Pairs (R : RingOps A relation) : Prod A A → Prod A A → Prop := Both R.eqv R.eqv

private theorem pairsEquivalence (law : R.Laws) : Equivalence (Pairs R) :=
  bothEquivalence law.equivalence law.equivalence

private theorem respects_pair (law : R.Laws) : Respects (Pairs R) (IdempotentPair R) :=
  fun _ _ e h => ⟨law.isIdempotent_congr e.left h.left,
    law.symm_trans (law.mul_congr e.left e.right) h.right⟩

private theorem respects_unit (law : R.Laws) :
    Respects (Pairs R) (fun p => R.eqv p.fst R.one) :=
  fun _ _ e h => law.symm_trans e.left h

/-- The pairs with multiplier one are all equal to `(1, 0)`. -/
private theorem count_keep (law : R.Laws) :
    HasCount (Pairs R) (fun p => And (IdempotentPair R p) (R.eqv p.fst R.one)) Nat.zero.succ :=
  hasCount_one ⟨R.one, R.zero⟩ ⟨⟨law.isIdempotent_one, law.mul_zero R.one⟩, law.refl _⟩
    (fun _ h => ⟨h.right, law.symm_trans (law.trans (law.mul_right h.right _) (law.one_mul _))
      h.left.right⟩)

/-- The pairs with multiplier zero are given by their shift. -/
private theorem count_pin (law : R.Laws) {k : Nat} (hK : HasCard R.eqv k) :
    HasCount (Pairs R) (fun p => And (IdempotentPair R p) (R.eqv p.fst R.zero)) k :=
  HasCount.image (pairsEquivalence law) hK (fun b => ⟨R.zero, b⟩)
    (fun b _ => ⟨⟨law.isIdempotent_zero, law.zero_mul b⟩, law.refl _⟩)
    (fun _ _ _ _ e => ⟨law.refl _, e⟩) (fun _ _ _ _ e => e.right)
    (fun p h => ⟨p.snd, True.intro, h.right, law.refl _⟩)

private theorem count_maps (law : R.Laws) {P : AxisAffine ι A → Prop} {m : Nat}
    (h : HasCount (Pointwise (Pairs R))
      (fun f : ι → Prod A A => P ⟨fun i => (f i).fst, fun i => (f i).snd⟩) m) :
    HasCount (Same R) P m :=
  HasCount.image (sameEquivalence law) h (fun f => ⟨fun i => (f i).fst, fun i => (f i).snd⟩)
    (fun _ p => p) (fun _ _ _ _ e => e) (fun _ _ _ _ e => e)
    (fun P p => ⟨fun i => ⟨P.mult i, P.shift i⟩, p, same_refl law P⟩)

/-- **The number of idempotent maps is a power.** If `a` pairs of a multiplier and a shift are
idempotent on one axis, there are `a ^ n` idempotent maps on `n` axes. No assumption on the
idempotent scalars is made. -/
theorem hasCount_idempotents (law : R.Laws) {n a : Nat} (axes : HasNumbering (Eq (α := ι)) n)
    (ha : HasCount (Both R.eqv R.eqv) (IdempotentPair R) a) :
    HasCount (Same R) (Idempotent (ι := ι) R) (Nat.pow a n) :=
  count_maps law (HasCount.congr
    (HasCount.functions_eq (pairsEquivalence law) axes ha (respects_pair law))
    (fun _ => Iff.symm (idempotent_iff law _)))

/-- Over a finite ring the idempotent pairs are finite in number. -/
private theorem exists_pairs (law : R.Laws) {k : Nat} (hK : HasCard R.eqv k) :
    Exists (HasCount (Pairs R) (IdempotentPair R)) :=
  have dec (a b : A) : Or (R.eqv a b) (Not (R.eqv a b)) :=
    HasCount.rel_or_not law.equivalence hK True.intro True.intro
  let ⟨_, _, ha⟩ := HasCard.count (pairsEquivalence law)
    (HasCard.prod law.equivalence law.equivalence hK hK) (respects_pair law)
    (fun p => match dec (R.mul p.fst p.fst) p.fst, dec (R.mul p.fst p.snd) R.zero with
      | .inl h, .inl g => .inl ⟨h, g⟩
      | .inr h, _ => .inr (fun t => h t.left)
      | _, .inr g => .inr (fun t => g t.right))
  ⟨_, ha⟩

/-- Over a finite ring and finitely many axes the idempotent maps are finite in number. -/
theorem exists_card_idempotents (law : R.Laws) {n k : Nat}
    (axes : HasNumbering (Eq (α := ι)) n) (hK : HasCard R.eqv k) :
    Exists (HasCount (Same R) (Idempotent (ι := ι) R)) :=
  let ⟨_, ha⟩ := exists_pairs law hK
  ⟨_, hasCount_idempotents law axes ha⟩

/-- **Idempotent maps that keep exactly `r` axes.** Over a nontrivial ring with `k` elements whose
only idempotents are zero and one, exactly `C(n, r) * k ^ (n - r)` idempotent maps on `n` axes
have multiplier one on exactly `r` of them. The ring is assumed finite; how its elements are
listed plays no role, and no equality test on it is needed. That the axes can be numbered means
that they are finite with a Boolean equality test. -/
theorem card_idempotents_of_rank (law : R.Laws) {n k : Nat}
    (axes : HasNumbering (Eq (α := ι)) n) (hK : HasCard R.eqv k)
    (nontrivial : Not (R.eqv R.zero R.one)) (only : R.OnlyTrivialIdempotents) (r : Nat) :
    HasCount (Same R) (fun P : AxisAffine ι A => And (Idempotent R P)
      (HasCount (Eq (α := ι)) (fun i => R.eqv (P.mult i) R.one) r))
      (Nat.mul (Nat.binomial n r) (Nat.pow k (Nat.sub n r))) :=
  have others : HasCount (Pairs R)
      (fun p => And (IdempotentPair R p) (Not (R.eqv p.fst R.one))) k :=
    HasCount.congr (count_pin law hK) (fun p => ⟨fun h => ⟨h.left, fun one =>
        nontrivial (law.symm_trans h.right one)⟩,
      fun h => ⟨h.left, Or.resolve_right (only p.fst h.left.left) h.right⟩⟩)
  have simplify : Eq (Nat.mul (Nat.pow Nat.zero.succ r) (Nat.pow k (Nat.sub n r)))
      (Nat.pow k (Nat.sub n r)) :=
    (congrArg (fun t => Nat.mul t _) (Nat.one_pow r)).trans (Nat.one_mul _)
  Eq.subst (motive := fun t => HasCount (Same R) _ (Nat.mul (Nat.binomial n r) t)) simplify
    (count_maps law (HasCount.congr
      (HasCount.functions_of_rank (pairsEquivalence law) axes (respects_pair law)
        (respects_unit law)
        (fun p _ => HasCount.rel_or_not law.equivalence hK (a := p.fst) (b := R.one)
          True.intro True.intro)
        (count_keep law) others r)
      (fun _ => ⟨fun h => ⟨(idempotent_iff law _).mpr h.left, h.right⟩,
        fun h => ⟨(idempotent_iff law _).mp h.left, h.right⟩⟩)))

private theorem pow_injective {a b n : Nat} (pos : Nat.lt Nat.zero n)
    (h : Eq (Nat.pow a n) (Nat.pow b n)) : Eq a b :=
  have ne : Not (Eq n Nat.zero) := fun e => Nat.lt_irrefl _
    (Eq.subst (motive := Nat.lt Nat.zero) e pos)
  have no {a b : Nat} (h : Eq (Nat.pow a n) (Nat.pow b n)) (l : Nat.lt a b) : False :=
    Nat.lt_irrefl _ (Eq.subst (motive := fun t => Nat.lt t (Nat.pow b n)) h
      ((Nat.pow_lt_pow_iff_left ne).mpr l))
  match Nat.lt_or_ge a b with
  | .inl l => False.elim (no h l)
  | .inr g => match Nat.eq_or_lt_of_le g with
    | .inl e => e.symm
    | .inr l => False.elim (no h.symm l)

/-- **The count of idempotent maps characterizes the ring.** On `n ≥ 1` axes over a ring with `k`
elements there are exactly `(1 + k) ^ n` idempotent maps if and only if the ring is nontrivial and
zero and one are its only idempotent elements. That the axes can be numbered means that they are
finite with a Boolean equality test. -/
theorem card_idempotents_eq_iff (law : R.Laws) {n k : Nat}
    (axes : HasNumbering (Eq (α := ι)) n) (pos : Nat.lt Nat.zero n) (hK : HasCard R.eqv k) :
    Iff (HasCount (Same R) (Idempotent (ι := ι) R) (Nat.pow (Nat.add Nat.zero.succ k) n))
      (And (Not (R.eqv R.zero R.one)) R.OnlyTrivialIdempotents) :=
  have split (nontrivial : Not (R.eqv R.zero R.one)) : HasCount (Pairs R)
      (fun p => Or (And (IdempotentPair R p) (R.eqv p.fst R.one))
        (And (IdempotentPair R p) (R.eqv p.fst R.zero))) (Nat.add Nat.zero.succ k) :=
    HasCount.union (count_keep law) (count_pin law hK)
      (fun _ _ h g e => nontrivial (law.symm_trans g.right (law.symm_trans e.left h.right)))
  ⟨fun h =>
    let ⟨a, ha⟩ := exists_pairs law hK
    have value : Eq a (Nat.add Nat.zero.succ k) := pow_injective pos
      (HasCount.unique (sameEquivalence law) (hasCount_idempotents law axes ha) h)
    have ha : HasCount (Pairs R) (IdempotentPair R) (Nat.add Nat.zero.succ k) :=
      Eq.subst (motive := HasCount _ _) value ha
    have nontrivial : Not (R.eqv R.zero R.one) := fun e =>
      have all (x : A) : R.eqv x R.zero :=
        law.trans (law.symm (law.mul_one x)) (law.trans (law.mul_left x (law.symm e))
          (law.mul_zero x))
      have one := HasCount.unique (pairsEquivalence law) ha
        (hasCount_one ⟨R.zero, R.zero⟩ ⟨law.isIdempotent_zero, law.mul_zero _⟩
          (fun p _ => ⟨all p.fst, all p.snd⟩))
      Nat.lt_irrefl Nat.zero (Eq.subst (motive := Nat.lt Nat.zero)
        (Nat.add_left_cancel (n := Nat.zero.succ) (k := Nat.zero) one)
        (hK.pos_iff.mpr ⟨R.zero, True.intro⟩))
    ⟨nontrivial, fun e he =>
      match HasCount.imp_of_eq (pairsEquivalence law) (split nontrivial) ha
        (fun _ h => h.elim (fun h => h.left) (fun h => h.left))
        (fun p q r h => match h with
          | .inl h => .inl ⟨respects_pair law p q r h.left, law.symm_trans r.left h.right⟩
          | .inr h => .inr ⟨respects_pair law p q r h.left, law.symm_trans r.left h.right⟩)
        (b := ⟨e, R.zero⟩) ⟨he, law.mul_zero e⟩ with
      | .inl h => .inr h.right
      | .inr h => .inl h.right⟩,
  fun ⟨nontrivial, only⟩ => hasCount_idempotents law axes
    (HasCount.congr (split nontrivial) (fun p => ⟨fun h => h.elim (fun h => h.left)
        (fun h => h.left),
      fun h => (only p.fst h.left).elim (fun z => .inr ⟨h, z⟩) (fun o => .inl ⟨h, o⟩)⟩))⟩

end AxisAffine
end Omega
