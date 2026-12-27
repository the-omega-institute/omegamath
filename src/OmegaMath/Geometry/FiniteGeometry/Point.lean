/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.Finite.Classes
public import OmegaMath.Geometry.FiniteGeometry.Count

/-!
Omega original.

The one-dimensional subspaces, or points, of a coordinate space over a division ring with `q`
elements. A subspace with `n` vectors has `m` points with `n = m (q - 1) + 1`, so the number of
points of a nonzero subspace is congruent to one modulo `q`. A plane has `q + 1` points.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteGeometry

open Omega Omega.FiniteCount Omega.FiniteIndex Subspace

variable {A : Type u} {relation : A → A → Prop} {R : RingOps A relation} {d q : Nat}

/-! ### Points -/

/-- Equal vectors have the same spans. -/
theorem isSpan_congr (law : R.Laws) {U : Subspace R d} {v w : Vec A d} (e : VecEq R v w)
    (h : U.IsSpan v) : U.IsSpan w :=
  fun x => Iff.trans (h x) ⟨fun ⟨a, g⟩ => ⟨a, fun i => law.trans (g i) (law.mul_left a (e i))⟩,
    fun ⟨a, g⟩ => ⟨a, fun i => law.trans (g i) (law.mul_left a (law.symm (e i)))⟩⟩

/-- Two spans of the same vector are equal. -/
theorem IsSpan.unique {U W : Subspace R d} {w : Vec A d} (h : U.IsSpan w) (g : W.IsSpan w) :
    Same U W :=
  fun v => Iff.trans (h v) (Iff.symm (g v))

/-- Over a numbered ring one map sends every vector to its span. -/
theorem exists_span_map (law : R.Laws) (hK : HasNumbering R.eqv q) (d : Nat) :
    Exists fun f : Vec A d → Subspace R d => ∀ w, (f w).IsSpan w :=
  let ⟨enter, back, _, be, _⟩ := HasNumbering.functions (scalarEquivalence law) hK d
  let ⟨f, hf⟩ := FiniteIndex.axisChoice (Subspace R d) (Nat.pow q d)
    (fun i U => U.IsSpan (back i)) (fun i => exists_span law hK (back i))
  ⟨fun w => f (enter w), fun w => isSpan_congr law (be w) (hf (enter w))⟩

/-- **Vectors and points.** A subspace with `n` vectors over a division ring with `p + 1` elements
has `m` one-dimensional subspaces, where `n = m p + 1`. -/
theorem exists_card_points (law : R.Laws) (div : R.IsDivision) {p : Nat}
    (hK : HasNumbering R.eqv p.succ) (U : Subspace R d) {n : Nat}
    (h : HasCount (VecEq R) U.Has n) :
    Exists fun m => And (HasCount Same (fun L : Subspace R d => And L.IsLine (Le L U)) m)
      (Eq n (Nat.mul m p).succ) :=
  have hV := vecEquivalence (d := d) law
  have hS := scalarEquivalence law
  let ⟨span, hspan⟩ := exists_span_map law hK d
  let K (v w : Vec A d) : Prop := Same (span v) (span w)
  let P (v : Vec A d) : Prop := And (U.Has v) (Not (VecEq R v (zero R)))
  have hSame := sameEquivalence (R := R) (d := d)
  have hKE : Equivalence K := ⟨fun v => hSame.refl (span v), hSame.symm, hSame.trans⟩
  have finer (v w : Vec A d) (e : VecEq R v w) : K v w :=
    (isSpan_congr law e (hspan v)).unique (hspan w)
  have multiple {v w : Vec A d} (k : K v w) : Exists fun a => VecEq R w (smul R a v) :=
    (hspan v w).mp ((k w).mpr ((hspan w).self law))
  have multiple_zero {v w : Vec A d} (k : K v w) (z : VecEq R v (zero R)) : VecEq R w (zero R) :=
    let ⟨a, e⟩ := multiple k
    fun i => law.trans (e i) (law.trans (law.mul_left a (z i)) (law.mul_zero a))
  have hP : Respects K P := fun _ _ k h =>
    let ⟨a, e⟩ := multiple k
    ⟨has_congr (hV.symm e) (has_smul a h.left),
      fun z => h.right (multiple_zero (hSame.symm k) z)⟩
  let ⟨one, rest, hone, hrest, sum⟩ := HasCount.split hV h
    (Q := fun v => VecEq R v (zero R)) (fun _ _ e z => hV.trans (hV.symm e) z)
    (fun v _ => vecEq_or_not law hK v (zero R))
  have single : Eq one Nat.zero.succ := HasCount.unique hV hone
    (hasCount_one (zero R) ⟨U.has_zero, hV.refl _⟩ (fun _ h => h.right))
  let ⟨none, units, hnone, hunits, total⟩ := HasCount.split hS (hK.hasCard hS)
    (Q := fun a => R.eqv a R.zero) (fun _ _ e z => law.symm_trans e z)
    (fun a _ => (HasNumbering.tested hS hK R.zero).or_not a)
  have noneOne : Eq none Nat.zero.succ := HasCount.unique hS hnone
    (hasCount_one R.zero ⟨True.intro, law.refl _⟩ (fun _ h => h.right))
  have unitsEq : Eq units p := Nat.succ.inj ((Nat.succ_eq_add_one units).trans
    ((Nat.add_comm units Nat.zero.succ).trans
      ((congrArg (fun t => Nat.add t units) noneOne).symm.trans total)))
  let ⟨m, _, hm⟩ := HasCount.exists_classes hKE finer hrest (fun v w _ _ =>
    match (span v).has_or_not w, vecEq_or_not law hK w (zero R), vecEq_or_not law hK v (zero R) with
    | .inr no, _, _ => .inr (fun k => no ((k w).mpr ((hspan w).self law)))
    | .inl _, .inl z, .inl z' => .inl (finer v w (hV.trans z' (hV.symm z)))
    | .inl _, .inl z, .inr n => .inr (fun k => n (multiple_zero (hSame.symm k) z))
    | .inl h, .inr n, _ => .inl (Le.antisymm
        (((hspan v).le_iff law).mpr
          (let ⟨a, e⟩ := (hspan v).exchange law div hK h n; (hspan w v).mpr ⟨a, e⟩))
        (((hspan w).le_iff law).mpr h)))
  have size (w : Vec A d) (hw : P w) : HasCount (VecEq R) (K w) p :=
    Eq.subst (motive := HasCount (VecEq R) (K w)) unitsEq
      (HasCount.image hV hunits (fun a => smul R a w)
        (fun a h => Le.antisymm
          (((hspan w).le_iff law).mpr
            (let ⟨b, hb⟩ := div.right a h.right
            (hspan (smul R a w) w).mpr ⟨b, fun i => law.symm (law.trans
              (law.symm (law.mul_assoc b a (w i)))
              (law.trans (law.mul_right hb (w i)) (law.one_mul (w i))))⟩))
          (((hspan (smul R a w)).le_iff law).mpr ((hspan w _).mpr ⟨a, hV.refl _⟩)))
        (fun _ _ _ _ e i => law.mul_right e (w i))
        (fun _ _ _ _ e => smul_injective law div hK hw.right e)
        (fun _ k =>
          let ⟨a, e⟩ := multiple k
          ⟨a, ⟨True.intro, fun z => (hP _ _ k hw).right (fun i => law.trans (e i)
            (law.trans (law.mul_right z (w i)) (law.zero_mul (w i))))⟩, e⟩))
  have vectors : Eq rest (Nat.mul m p) := HasCount.unique hV hrest
    (HasCount.of_classes hV hKE finer hP hm size)
  ⟨m, HasCount.image hSame hm span
      (fun v h => ⟨⟨v, h.right, hspan v⟩, ((hspan v).le_iff law).mpr h.left⟩)
      (fun _ _ _ _ k => k) (fun _ _ _ _ k => k)
      (fun L ⟨⟨w, n, hL⟩, le⟩ => ⟨w, ⟨le w (hL.self law), n⟩, hL.unique (hspan w)⟩),
    sum.symm.trans ((congrArg (fun t => Nat.add t rest) single).trans
      ((Nat.add_comm _ rest).trans (congrArg Nat.succ vectors)))⟩

end Omega.FiniteGeometry
