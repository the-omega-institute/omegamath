/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Geometry.FiniteGeometry.Count

/-!
Omega original.

Orthocomplements from pairings of vectors. A pairing relates every nonzero vector to the vectors of
one line, symmetrically and with no vector on its own line. When the only subspaces are zero, the
lines and the whole space, the vectors paired with every nonzero vector of a subspace form an
orthocomplement. Spaces with at most one coordinate have a pairing.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteGeometry

open Omega Omega.FiniteCount Omega.FiniteIndex Subspace

variable {A : Type u} {relation : A → A → Prop} {R : RingOps A relation} {d q : Nat}

/-- The map reverses inclusions, is its own inverse and sends every subspace to a complement. -/
def IsOrthocomplement (perp : Subspace R d → Subspace R d) : Prop :=
  And (Reversing perp) (And (∀ U, Same (perp (perp U)) U) (∀ U, IsComplement U (perp U)))

/-- The relation `T` pairs nonzero vectors: the vectors related to `u` form a subspace with a
Boolean test that depends only on the line of `u`, the relation is symmetric on nonzero vectors,
only zero is related to itself, and a subspace with a nonzero vector `u` is the whole space or
the line of `u`. In the second case some nonzero `w` is related to `u`, everything related to `w`
is a multiple of `u`, and `u` and `w` span the space. -/
structure IsPairing (R : RingOps A relation) (T : Vec A d → Vec A d → Prop) : Prop where
  linear : ∀ u, IsLinear R (T u)
  tested : ∀ u, Tested (T u)
  congr : ∀ u u' v, VecEq R u u' → T u v → T u' v
  multiple : ∀ a u v, Not (VecEq R (smul R a u) (zero R)) → T u v → T (smul R a u) v
  symm : ∀ u v, Not (VecEq R u (zero R)) → Not (VecEq R v (zero R)) → T u v → T v u
  apart : ∀ u, T u u → VecEq R u (zero R)
  shape : ∀ (U : Subspace R d) (u : Vec A d), U.Has u → Not (VecEq R u (zero R)) →
    Or (∀ v, U.Has v) (And (U.IsSpan u) (Exists fun w => And (And (Not (VecEq R w (zero R)))
      (T u w)) (And (∀ v, T w v → Exists fun a => VecEq R v (smul R a u))
        (∀ v, Exists fun a => Exists fun b => VecEq R v (combine R u w a b)))))

/-- **Every pairing gives an orthocomplement**, which sends a subspace to the vectors that are
paired with each of its nonzero vectors. -/
theorem IsPairing.exists_orthocomplement (law : R.Laws) (hK : HasNumbering R.eqv q)
    {T : Vec A d → Vec A d → Prop} (h : IsPairing R T) :
    Exists fun perp : Subspace R d → Subspace R d => IsOrthocomplement perp :=
  have hV := vecEquivalence (d := d) law
  let P (U : Subspace R d) (v : Vec A d) : Prop :=
    ∀ u, U.Has u → Not (VecEq R u (zero R)) → T u v
  have linear (U : Subspace R d) : IsLinear R (P U) :=
    ⟨fun v w e p u hu n => (h.linear u).left v w e (p u hu n),
      fun u _ _ => (h.linear u).right.left,
      fun v w p r u hu n => (h.linear u).right.right.left v w (p u hu n) (r u hu n),
      fun a v p u hu n => (h.linear u).right.right.right a v (p u hu n)⟩
  let ⟨m, hm⟩ : Tested (fun p : Prod (Subspace R d) (Vec A d) => P p.fst p.snd) :=
    Tested.forall_of_numbering hV (HasNumbering.functions (scalarEquivalence law) hK d)
      (fun _ u u' e t hu n => h.congr u u' _ e (t (has_congr (hV.symm e) hu)
        (fun z => n (hV.trans (hV.symm e) z))))
      (fun u => Tested.imp ⟨fun p => p.fst.member u, fun _ => Iff.rfl⟩
        (Tested.imp (Tested.const (match vecEq_or_not law hK u (zero R) with
          | .inl z => .inr (fun n => n z)
          | .inr n => .inl n))
          (Tested.comp (h.tested u) (fun p : Prod (Subspace R d) (Vec A d) => p.snd))))
  let perp (U : Subspace R d) : Subspace R d :=
    ⟨fun v => m ⟨U, v⟩, fun v w e p => (hm ⟨U, w⟩).mpr ((linear U).left v w e ((hm ⟨U, v⟩).mp p)),
      (hm ⟨U, _⟩).mpr (linear U).right.left,
      fun v w p r => (hm ⟨U, _⟩).mpr
        ((linear U).right.right.left v w ((hm ⟨U, v⟩).mp p) ((hm ⟨U, w⟩).mp r)),
      fun a v p => (hm ⟨U, _⟩).mpr ((linear U).right.right.right a v ((hm ⟨U, v⟩).mp p))⟩
  have has (U : Subspace R d) (v : Vec A d) : Iff ((perp U).Has v) (P U v) := hm ⟨U, v⟩
  have meet (U : Subspace R d) (v : Vec A d) (hv : U.Has v) (pv : (perp U).Has v) :
      VecEq R v (zero R) :=
    match vecEq_or_not law hK v (zero R) with
    | .inl z => z
    | .inr n => h.apart v ((has U v).mp pv v hv n)
  have paired (U : Subspace R d) {u w : Vec A d} (hU : U.IsSpan u) (t : T u w) : (perp U).Has w :=
    (has U w).mpr (fun u' hu n =>
      let ⟨a, e⟩ := (hU u').mp hu
      h.congr _ _ w (hV.symm e) (h.multiple a u w (fun z => n (hV.trans e z)) t))
  ⟨perp, fun U W le v p => (has U v).mpr (fun u hu => (has W v).mp p u (le u hu)),
    fun U v => ⟨fun p =>
        match vecEq_or_not law hK v (zero R) with
        | .inl z => has_congr (hV.symm z) U.has_zero
        | .inr n =>
          match nonzero_or_zero law hK U with
          | .inr only => False.elim (n (h.apart v ((has (perp U) v).mp p v
              ((has U v).mpr (fun u hu s => False.elim (s (only u hu)))) n)))
          | .inl ⟨u, hu, nu⟩ =>
            match h.shape U u hu nu with
            | .inl all => all v
            | .inr ⟨hU, w, ⟨nw, t⟩, back, _⟩ =>
              (hU v).mpr (back v ((has (perp U) v).mp p w (paired U hU t) nw)),
      fun hv => (has (perp U) v).mpr (fun w hw nw =>
        match vecEq_or_not law hK v (zero R) with
        | .inl z => (h.linear w).left _ _ (hV.symm z) (h.linear w).right.left
        | .inr n => h.symm v w n nw ((has U w).mp hw v hv n))⟩,
    fun U => ⟨meet U, fun v =>
      match nonzero_or_zero law hK U with
      | .inr only => ⟨zero R, v, ⟨U.has_zero,
          (has U v).mpr (fun u hu s => False.elim (s (only u hu)))⟩,
          fun _ => law.symm (law.zero_add _)⟩
      | .inl ⟨u, hu, nu⟩ =>
        match h.shape U u hu nu with
        | .inl all => ⟨v, zero R, ⟨all v, (perp U).has_zero⟩, fun _ => law.symm (law.add_zero _)⟩
        | .inr ⟨hU, w, ⟨_, t⟩, _, spans⟩ =>
          let ⟨a, b, e⟩ := spans v
          ⟨smul R a u, smul R b w, ⟨has_smul a hu, has_smul b (paired U hU t)⟩, e⟩⟩⟩

/-- With at most one coordinate, every vector is a multiple of every nonzero vector. -/
theorem exists_multiple (law : R.Laws) (div : R.IsDivision) : (d : Nat) →
    Nat.le d Nat.zero.succ → (u v : Vec A d) → Not (VecEq R u (zero R)) →
    Exists fun a => VecEq R v (smul R a u)
  | .zero, _, _, _, _ => ⟨R.zero, fun i => False.elim (elimZero i)⟩
  | .succ .zero, _, u, v, n =>
    have first {p : FiniteIndex Nat.zero.succ → Prop} (h : p .zero) (i) : p i :=
      all_succ h (fun i => False.elim (elimZero i)) i
    let ⟨b, hb⟩ := div.right (u .zero) (fun z =>
      n (first (p := fun i => R.eqv (u i) R.zero) z))
    ⟨R.mul (v .zero) b, first (p := fun i => R.eqv (v i) (R.mul (R.mul (v .zero) b) (u i)))
      (law.symm (law.trans (law.mul_assoc _ b _) (law.trans (law.mul_left _ hb) (law.mul_one _))))⟩
  | .succ (.succ _), l, _, _, _ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ l))

/-- With at most one coordinate, relating every vector to zero alone is a pairing. -/
theorem isPairing_line (law : R.Laws) (div : R.IsDivision) (hK : HasNumbering R.eqv q)
    (small : Nat.le d Nat.zero.succ) :
    IsPairing (d := d) R (fun _ v => VecEq R v (zero R)) :=
  have hV := vecEquivalence (d := d) law
  ⟨fun _ => ⟨fun _ _ e z => hV.trans (hV.symm e) z, hV.refl _,
      fun _ _ z z' i => law.trans (law.add_congr (z i) (z' i)) (law.add_zero _),
      fun a _ z i => law.trans (law.mul_left a (z i)) (law.mul_zero a)⟩,
    fun _ => HasNumbering.tested hV
      (HasNumbering.functions (scalarEquivalence law) hK d) (zero R),
    fun _ _ _ _ z => z, fun _ _ _ _ z => z, fun _ _ _ n z => False.elim (n z), fun _ z => z,
    fun _ u hu n => .inl (fun v =>
      let ⟨a, e⟩ := exists_multiple law div d small u v n
      has_congr (hV.symm e) (has_smul a hu))⟩

end Omega.FiniteGeometry
