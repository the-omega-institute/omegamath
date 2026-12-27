/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Ring.AxisAffine.Count

/-!
Omega original.

Over a ring whose only idempotents are zero and one, an idempotent axiswise affine map is a set of
kept axes together with a fixed value on every other axis. This holds for infinite rings as well.
-/

noncomputable section

@[expose] public section

namespace Omega.AxisAffine

open FiniteCount

variable {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}

/-- The map that keeps the axes where `S` is true and sends every other axis `i` to `b i`. -/
def keepOrPin (R : RingOps A relation) (S : ι → Bool) (b : ι → A) : AxisAffine ι A :=
  ⟨fun i => Bool.rec (motive := fun _ => A) R.zero R.one (S i),
    fun i => Bool.rec (motive := fun _ => A) (b i) R.zero (S i)⟩

/-- **The idempotent maps are the choices of kept axes and of values on the others.** Let zero and
one be different and the only idempotents of the ring, which may be infinite, and let the axes be
numbered. Every map that keeps the axes in `S` and pins the others is idempotent; every idempotent
map is of this form; two such maps are equal exactly when the sets are and the values agree on the
axes that are not kept; and the map keeps `r` axes exactly when `S` has `r` elements. -/
theorem idempotents_are_kept_axes_and_pins (law : R.Laws) {n : Nat}
    (axes : HasNumbering (Eq (α := ι)) n) (nontrivial : Not (R.eqv R.zero R.one))
    (only : R.OnlyTrivialIdempotents) :
    And (∀ (S : ι → Bool) (b : ι → A), Idempotent R (keepOrPin R S b))
      (And (∀ P : AxisAffine ι A, Idempotent R P →
          Exists fun S : ι → Bool => Same R P (keepOrPin R S P.shift))
        (And (∀ (S S' : ι → Bool) (b b' : ι → A),
            Iff (Same R (keepOrPin R S b) (keepOrPin R S' b'))
              (And (∀ i, Eq (S i) (S' i)) (∀ i, Eq (S i) .false → R.eqv (b i) (b' i))))
          (∀ (S : ι → Bool) (b : ι → A) (r : Nat),
            Iff (HasCount (Eq (α := ι)) (fun i => R.eqv ((keepOrPin R S b).mult i) R.one) r)
              (HasCount (Eq (α := ι)) (fun i => Eq (S i) .true) r)))) :=
  let mult (t : Bool) : A := Bool.rec (motive := fun _ => A) R.zero R.one t
  let shift (t : Bool) (x : A) : A := Bool.rec (motive := fun _ => A) x R.zero t
  have absurd {p : Prop} (e : Eq Bool.false Bool.true) : p :=
    False.elim (Bool.ne_false_of_eq_true e rfl)
  have local_idempotent (t : Bool) (x : A) : And (R.eqv (R.mul (mult t) (mult t)) (mult t))
      (R.eqv (R.mul (mult t) (shift t x)) R.zero) :=
    Bool.rec (motive := fun t => And (R.eqv (R.mul (mult t) (mult t)) (mult t))
        (R.eqv (R.mul (mult t) (shift t x)) R.zero))
      ⟨law.isIdempotent_zero, law.zero_mul x⟩ ⟨law.isIdempotent_one, law.mul_zero R.one⟩ t
  have local_same (t t' : Bool) (x x' : A) :
      Iff (And (R.eqv (mult t) (mult t')) (R.eqv (shift t x) (shift t' x')))
        (And (Eq t t') (Eq t .false → R.eqv x x')) :=
    Bool.rec (motive := fun t => ∀ t', Iff
        (And (R.eqv (mult t) (mult t')) (R.eqv (shift t x) (shift t' x')))
        (And (Eq t t') (Eq t .false → R.eqv x x')))
      (Bool.rec ⟨fun h => ⟨rfl, fun _ => h.right⟩, fun h => ⟨law.refl _, h.right rfl⟩⟩
        ⟨fun h => False.elim (nontrivial h.left), fun h => absurd h.left⟩)
      (Bool.rec ⟨fun h => False.elim (nontrivial (law.symm h.left)), fun h => absurd h.left.symm⟩
        ⟨fun _ => ⟨rfl, fun e => absurd e.symm⟩, fun _ => ⟨law.refl _, law.refl _⟩⟩) t t'
  have kept (t : Bool) : Iff (R.eqv (mult t) R.one) (Eq t .true) :=
    Bool.rec (motive := fun t => Iff (R.eqv (mult t) R.one) (Eq t .true))
      ⟨fun h => False.elim (nontrivial h), fun h => absurd h⟩
      ⟨fun _ => rfl, fun _ => law.refl _⟩ t
  ⟨fun S b => (idempotent_iff law _).mpr (fun i => local_idempotent (S i) (b i)),
    fun P hP =>
      let ⟨enter, back, _, be, _⟩ := axes
      AxisChoice.of_retract (FiniteIndex.axisChoice Bool n) enter back be
        (fun i t => And (R.eqv (P.mult i) (mult t)) (R.eqv (P.shift i) (shift t (P.shift i))))
        (fun i => have h := (idempotent_iff law P).mp hP i
          match only _ h.left with
          | .inl zero => ⟨.false, zero, law.refl _⟩
          | .inr one => ⟨.true, one, law.symm_trans
              (law.trans (law.mul_right one _) (law.one_mul _)) h.right⟩),
    fun S S' b b' => ⟨fun h =>
        ⟨fun i => ((local_same (S i) (S' i) (b i) (b' i)).mp (h i)).left,
          fun i => ((local_same (S i) (S' i) (b i) (b' i)).mp (h i)).right⟩,
      fun h i => (local_same (S i) (S' i) (b i) (b' i)).mpr ⟨h.left i, h.right i⟩⟩,
    fun S _ _ => ⟨fun h => h.congr (fun i => kept (S i)),
      fun h => h.congr (fun i => (kept (S i)).symm)⟩⟩

end Omega.AxisAffine
