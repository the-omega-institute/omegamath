/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Geometry.FiniteGeometry.Plane
public import OmegaMath.Geometry.FiniteGeometry.Point
public import OmegaMath.Geometry.FiniteGeometry.SelfOrthogonal

/-!
Omega original.

The coordinate spaces over a finite division ring whose subspaces have an orthocomplement: those
with at most one coordinate, and the planes over an odd number of scalars.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteGeometry

open Omega Omega.Arithmetic Omega.FiniteCount Omega.FiniteIndex Subspace

variable {A : Type u} {relation : A → A → Prop} {R : RingOps A relation} {d q : Nat}

private theorem prime_two : IsPrime two :=
  ⟨Nat.le_refl _, fun d ⟨k, e⟩ => match d with
    | .zero => False.elim (Nat.succ_ne_zero _ (e.trans (Nat.zero_mul k)))
    | .succ .zero => .inl rfl
    | .succ (.succ d) => match k with
      | .zero => False.elim (Nat.succ_ne_zero _ e)
      | .succ k =>
        have le : Nat.le d.succ.succ two := Eq.subst (motive := Nat.le _) e.symm
          (Nat.le_add_left d.succ.succ (Nat.mul d.succ.succ k))
        .inr (Nat.le_antisymm le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d))))⟩

private theorem even_ne_odd : (c k : Nat) → Not (Eq (Nat.mul two c) (Nat.mul two k).succ)
  | .zero, _, e => Nat.succ_ne_zero _ e.symm
  | .succ _, .zero, e => Nat.succ_ne_zero _ (Nat.succ.inj e)
  | .succ c, .succ k, e => even_ne_odd c k (Nat.succ.inj (Nat.succ.inj e))

/-- **In a division ring with an odd number of elements, two is not zero.** -/
theorem two_ne_zero_of_odd (law : R.Laws) (div : R.IsDivision) (hK : HasNumbering R.eqv q)
    {k : Nat} (odd : Eq q (Nat.mul two k).succ) : Not (R.eqv (R.add R.one R.one) R.zero) :=
  fun z =>
    have hS := scalarEquivalence law
    let ⟨c, e⟩ := HasCount.fixed_points (l := two) hS (P := fun _ => True)
      (s := fun x => R.add x R.one)
      (fun _ _ _ h => h) (fun _ _ h => law.add_right h _) (fun _ h => h) prime_two
      (fun x _ => law.trans (law.add_assoc x R.one R.one)
        (law.trans (law.add_left x z) (law.add_zero x)))
      (hK.hasCard hS) (f := .zero) (hasCount_zero (fun x h => div.left (law.add_left_cancel
        (a := x) (law.trans h.right (law.symm (law.add_zero x))))))
    even_ne_odd c k ((Nat.zero_add _).symm.trans (e.symm.trans odd))

/-- **An orthocomplement of a plane forces an odd number of scalars**, because it pairs the `q + 1`
lines and fixes none. -/
theorem IsOrthocomplement.odd (law : R.Laws) (div : R.IsDivision) (hK : HasNumbering R.eqv q)
    {perp : Subspace R two → Subspace R two} (h : IsOrthocomplement perp) :
    Exists fun k => Eq q (Nat.mul two k).succ :=
  have hV := vecEquivalence (d := two) law
  let ⟨reverse, twice, complement⟩ := h
  have line (L : Subspace R two) (hL : L.IsLine) : (perp L).IsLine :=
    let ⟨w, nw, span⟩ := hL
    have missed : Not ((perp L).Has w) := fun m =>
      nw ((complement L).left w (span.self law) m)
    match nonzero_or_zero law hK (perp L) with
    | .inl ⟨u, hu, nu⟩ => ⟨u, nu, isSpan_of_proper law div hK hu nu missed⟩
    | .inr only =>
      have all (v : Vec A two) : L.Has v :=
        let ⟨u, w, ⟨hu, hw⟩, e⟩ := (complement L).right v
        has_congr (hV.symm (hV.trans e (fun i => law.trans (law.add_left (u i) (only w hw i))
          (law.add_zero (u i))))) hu
      let ⟨a, ha⟩ := (span (pair R.one R.zero)).mp (all _)
      let ⟨b, hb⟩ := (span (pair R.zero R.one)).mp (all _)
      have na : Not (R.eqv a R.zero) := fun z => div.left (law.trans (ha .zero)
        (law.trans (law.mul_right z _) (law.zero_mul _)))
      have nb : R.eqv (snd w) R.zero :=
        div.right_eq_zero_of_mul law na (law.symm (ha (.succ .zero)))
      False.elim (div.left (law.trans (hb (.succ .zero))
        (law.trans (law.mul_left b nb) (law.mul_zero b))))
  have free (L : Subspace R two) (p : And L.IsLine (Same (perp L) L)) : False :=
    let ⟨⟨w, nw, span⟩, same⟩ := p
    nw ((complement L).left w (span.self law) ((same w).mpr (span.self law)))
  let ⟨c, e⟩ := HasCount.fixed_points (l := two) (sameEquivalence (R := R) (d := two))
    (P := fun L => L.IsLine)
    (fun _ _ same ⟨w, nw, span⟩ => ⟨w, nw, fun v => Iff.trans (Iff.symm (same v)) (span v)⟩)
    (s := perp) (fun _ _ same => Reversing.congr reverse same) line prime_two
    (fun U _ => twice U) (card_points_plane law div hK) (f := .zero) (hasCount_zero free)
  match c with
  | .zero => False.elim (Nat.succ_ne_zero _ e)
  | .succ k => ⟨k, Nat.succ.inj (e.trans (Nat.zero_add _))⟩

/-- **A finite coordinate space has an orthocomplement exactly in dimension at most one, or in
dimension two over an odd number of scalars.** Let `K` be a division ring, not assumed commutative,
with a numbering of its `q` elements. The subspaces of `K ^ d` have an order-reversing involution
that sends every subspace to a complement if and only if `d ≤ 1`, or `d = 2` and `q` is odd. The
space is `K ^ d` and subspaces have a Boolean membership function; both restrict the classical
statement for spaces of any dimension and arbitrary subspaces. -/
theorem exists_orthocomplement_iff (law : R.Laws) (div : R.IsDivision)
    (hK : HasNumbering R.eqv q) :
    Iff (Exists fun perp : Subspace R d → Subspace R d => IsOrthocomplement perp)
      (Or (Nat.le d Nat.zero.succ)
        (And (Eq d two) (Exists fun k => Eq q (Nat.mul two k).succ))) :=
  ⟨fun ⟨perp, h⟩ => match d, perp, h with
      | .zero, _, _ => .inl (Nat.zero_le _)
      | .succ .zero, _, _ => .inl (Nat.le_refl _)
      | .succ (.succ .zero), _, h => .inr ⟨rfl, h.odd law div hK⟩
      | .succ (.succ (.succ d)), perp, h =>
        let ⟨U, ⟨w, nw, span⟩, le⟩ := exists_self_orthogonal law div hK
          (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d))))
          perp perp h.left h.left h.right.left h.right.left
        False.elim (nw ((h.right.right U).left w (span.self law) (le w (span.self law)))),
    fun h => match h with
      | .inl small => (isPairing_line law div hK small).exists_orthocomplement law hK
      | .inr ⟨e, _, odd⟩ => Eq.subst (motive := fun d => Exists fun perp :
            Subspace R d → Subspace R d => IsOrthocomplement perp) e.symm
          (IsPairing.exists_orthocomplement law hK
            (isPairing_reflected law div hK (two_ne_zero_of_odd law div hK odd)))⟩

/-! ### Why membership is tested -/

/-- **Complements of arbitrary subspaces would decide every proposition.** For a proposition `p`,
the vectors of `K ^ (n + 1)` that are zero unless `p` holds form a subspace in the sense of
predicates. If it has a complement among such predicates, then `p` holds or fails. -/
theorem or_not_of_complement (law : R.Laws) (one : Not (R.eqv R.one R.zero)) (n : Nat) (p : Prop) :
    And (IsLinear (d := n.succ) R (fun v => Or (VecEq R v (zero R)) p))
      (∀ N : Vec A n.succ → Prop, IsLinear R N →
        (∀ v, Or (VecEq R v (zero R)) p → N v → VecEq R v (zero R)) →
        (∀ v, Exists fun u => Exists fun w =>
          And (And (Or (VecEq R u (zero R)) p) (N w)) (VecEq R v (add R u w))) →
        Or p (Not p)) :=
  have hV := vecEquivalence (d := n.succ) law
  ⟨⟨fun _ _ e h => h.elim (fun z => .inl (hV.trans (hV.symm e) z)) .inr, .inl (hV.refl _),
      fun _ _ h g => h.elim (fun z => g.elim (fun z' => .inl (fun i =>
        law.trans (law.add_congr (z i) (z' i)) (law.add_zero _))) .inr) .inr,
      fun a _ h => h.elim (fun z => .inl (fun i =>
        law.trans (law.mul_left a (z i)) (law.mul_zero a))) .inr⟩,
    fun _ linear disjoint sum =>
      let ⟨_, w, ⟨hu, hw⟩, e⟩ := sum (fun _ => R.one)
      match hu with
      | .inr h => .inl h
      | .inl z => .inr (fun h => one (disjoint (fun _ => R.one) (.inr h)
          (linear.left w _ (fun i => law.symm (law.trans (e i)
            (law.trans (law.add_right (z i) (w i)) (law.zero_add (w i))))) hw) .zero))⟩

end Omega.FiniteGeometry
