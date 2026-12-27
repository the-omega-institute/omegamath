/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Ring.AxisAffine.Maximal
public import OmegaMath.Algebra.Ring.Division

/-!
Omega original.

Axiswise affine maps compared by an order on their values: `P` entails `Q` when at every point
the value of `P` is at most the value of `Q`. Composing with any map on the right preserves
entailment. Composing on the left does so exactly for the maps that preserve the order on points.
Over a division ring whose order has a least and a greatest value on each axis, these are the
idempotent maps.
-/

noncomputable section

@[expose] public section

namespace Omega.AxisAffine

variable {ι : Type v} {A : Type u} {relation : A → A → Prop} (R : RingOps A relation)
  (le : ι → A → A → Prop)

/-- One point is at most another when it is so on every axis. Each axis has its own order. -/
def LePoint (x y : ι → A) : Prop := ∀ i, le i (x i) (y i)

/-- The map `P` entails the map `Q` when at every point the value of `P` is at most the value
of `Q`. -/
def Entails (P Q : AxisAffine ι A) : Prop := ∀ x, LePoint le (act R P x) (act R Q x)

/-- The action of the map preserves the order on points. -/
def Monotone (S : AxisAffine ι A) : Prop :=
  ∀ x y, LePoint le x y → LePoint le (act R S x) (act R S y)

/-- The order on each axis respects the comparison of ring elements. -/
def RespectsOrder : Prop :=
  ∀ i {a b c d : A}, R.eqv a b → R.eqv c d → le i a c → le i b d

/-- The order on each axis is reflexive and antisymmetric, with a least value `low` and a
greatest value `high` that differ. Transitivity is not needed. -/
structure BoundedOrder (low high : ι → A) : Prop where
  respects : RespectsOrder R le
  refl : ∀ i a, le i a a
  antisymm : ∀ i {a b : A}, le i a b → le i b a → R.eqv a b
  low_le : ∀ i a, le i (low i) a
  le_high : ∀ i a, le i a (high i)
  low_ne_high : ∀ i, Not (R.eqv (low i) (high i))

variable {R} {le} (law : R.Laws)
include law

/-- Composing two maps with the same map on the right preserves entailment. -/
theorem Entails.comp_right (resp : RespectsOrder R le) {P Q : AxisAffine ι A}
    (h : Entails R le P Q) (S : AxisAffine ι A) : Entails R le (comp R P S) (comp R Q S) :=
  fun x i => resp i (law.symm (act_comp law P S x i)) (law.symm (act_comp law Q S x i))
    (h (act R S x) i)

/-- One constant map entails another exactly when its value is at most the other value. -/
theorem entails_constantMap_iff (resp : RespectsOrder R le) (x y : ι → A) :
    Iff (Entails R le (constantMap R x) (constantMap R y)) (LePoint le x y) :=
  have value (c z : ι → A) (i : ι) : R.eqv (act R (constantMap R c) z i) (c i) :=
    act_of_pin law (P := constantMap R c) (law.refl _) z
  Iff.intro (fun h i => resp i (value x x i) (value y x i) (h x i))
    (fun h z i => resp i (law.symm (value x z i)) (law.symm (value y z i)) (h i))

/-- Let a relation on maps not distinguish equal maps, and let it compare constant maps by the
order of their values. If composing with `S` on the left preserves the relation, then `S`
preserves the order on points. -/
theorem monotone_of_comp_left {E : AxisAffine ι A → AxisAffine ι A → Prop}
    (congr : ∀ {P P' Q Q'}, Same R P P' → Same R Q Q' → E P Q → E P' Q')
    (constants : ∀ x y, Iff (E (constantMap R x) (constantMap R y)) (LePoint le x y))
    {S : AxisAffine ι A} (h : ∀ P Q, E P Q → E (comp R S P) (comp R S Q)) :
    Monotone R le S :=
  have move (c : ι → A) :
      Same R (comp R S (constantMap R c)) (constantMap R (act R S c)) :=
    fun i => And.intro (law.mul_zero (S.mult i)) (law.refl _)
  fun x y hxy => (constants _ _).mp
    (congr (move x) (move y) (h _ _ ((constants x y).mpr hxy)))

/-- Composing with `S` on the left preserves entailment exactly when `S` preserves the order on
points. -/
theorem comp_left_iff_monotone (resp : RespectsOrder R le) (S : AxisAffine ι A) :
    Iff (∀ P Q, Entails R le P Q → Entails R le (comp R S P) (comp R S Q)) (Monotone R le S) :=
  Iff.intro
    (monotone_of_comp_left law
      (fun hP hQ h x i => resp i (act_congr law hP (fun _ => law.refl _) i)
        (act_congr law hQ (fun _ => law.refl _) i) (h x i))
      (entails_constantMap_iff law resp))
    (fun mono P Q h x i => resp i (law.symm (act_comp law S P x i))
      (law.symm (act_comp law S Q x i)) (mono _ _ (h x) i))

/-- In a division ring an affine map with two different fixed values is the identity. -/
private theorem unit_of_fixed (div : R.IsDivision) {a b s t : A} (apart : Not (R.eqv s t))
    (hs : R.eqv (R.add (R.mul a s) b) s) (ht : R.eqv (R.add (R.mul a t) b) t) :
    And (R.eqv a R.one) (R.eqv b R.zero) :=
  have split : R.eqv (R.add (R.mul a (R.sub s t)) t) s :=
    law.trans (law.add_left _ (law.symm ht)) (law.trans (law.symm (law.add_assoc _ _ b))
      (law.trans (law.add_right (law.trans (law.symm (law.mul_add a _ t))
        (law.mul_left a (law.sub_add_cancel s t))) b) hs))
  have one : R.eqv a R.one := RingOps.IsDivision.cancel_right law div
    (fun zero => apart ((law.sub_eq_zero_iff s t).mp zero))
    (law.trans (law.add_right_cancel (law.trans_symm split (law.sub_add_cancel s t)))
      (law.symm (law.one_mul _)))
  And.intro one ((law.add_eq_right_iff b s).mp (law.trans (law.add_comm b s)
    (law.trans (law.add_right (law.symm (law.trans (law.mul_right one s) (law.one_mul s))) b)
      hs)))

/-- **Over a division ring with a bounded order on each axis, a map preserves the order on
points exactly when it is idempotent.** A nonzero multiplier makes the map reach every value of
the axis, so an order-preserving map fixes the least and the greatest value and is the
identity there. -/
theorem monotone_iff_idempotent (div : R.IsDivision)
    (dec : ∀ a, Or (R.eqv a R.zero) (Not (R.eqv a R.zero))) {low high : ι → A}
    (ord : BoundedOrder R le low high) (S : AxisAffine ι A) :
    Iff (Monotone R le S) (Idempotent R S) :=
  have trivial : R.OnlyTrivialIdempotents := law.onlyTrivialIdempotents_of_mul_eq_zero
    (fun a _ h => Or.elim (dec a) Or.inl
      (fun nonzero => Or.inr (RingOps.IsDivision.right_eq_zero_of_mul law div nonzero h)))
  have same {i : ι} {a b c d : A} (h : R.eqv a b) (g : R.eqv c d) : le i a c → le i b d :=
    ord.respects i h g
  Iff.intro
    (fun mono i =>
      have reached (nonzero : Not (R.eqv (S.mult i) R.zero)) (t : A) :
          Exists fun z => R.eqv (R.add (R.mul (S.mult i) z) (S.shift i)) t :=
        Exists.elim (RingOps.IsDivision.right_inverse law div nonzero) (fun c hc =>
          Exists.intro (R.mul c (R.sub t (S.shift i))) ((law.add_eq_iff_eq_sub _ _ _).mpr
            (law.trans (law.symm (law.mul_assoc _ c _))
              (law.trans (law.mul_right hc _) (law.one_mul _)))))
      have kept (nonzero : Not (R.eqv (S.mult i) R.zero)) :
          And (R.eqv (S.mult i) R.one) (R.eqv (S.shift i) R.zero) :=
        unit_of_fixed law div (ord.low_ne_high i)
          (Exists.elim (reached nonzero (low i)) (fun z hz => ord.antisymm i
            (same (law.refl _) hz (mono low (fun _ => z) (fun j => ord.low_le j z) i))
            (ord.low_le i _)))
          (Exists.elim (reached nonzero (high i)) (fun z hz => ord.antisymm i
            (ord.le_high i _)
            (same hz (law.refl _) (mono (fun _ => z) high (fun j => ord.le_high j z) i))))
      And.intro
        (Or.elim (dec (S.mult i))
          (fun zero => law.isIdempotent_congr (law.symm zero) law.isIdempotent_zero)
          (fun nonzero => law.isIdempotent_congr (law.symm (kept nonzero).left)
            law.isIdempotent_one))
        ((law.add_eq_right_iff _ (S.shift i)).mpr (Or.elim (dec (S.mult i))
          (fun zero => law.trans (law.mul_right zero _) (law.zero_mul _))
          (fun nonzero => law.trans (law.mul_left _ (kept nonzero).right) (law.mul_zero _)))))
    (fun idem x y h i => Or.elim (keeps_or_pins law trivial idem i)
      (fun keep => same (law.symm (keep.right x)) (law.symm (keep.right y)) (h i))
      (fun pin => same (law.symm (pin.right x)) (law.symm (pin.right y)) (ord.refl i _)))

/-- **Over a division ring with a bounded order on each axis, composing with `S` on the left
preserves entailment exactly when `S` is idempotent.** -/
theorem comp_left_iff_idempotent (div : R.IsDivision)
    (dec : ∀ a, Or (R.eqv a R.zero) (Not (R.eqv a R.zero))) {low high : ι → A}
    (ord : BoundedOrder R le low high) (S : AxisAffine ι A) :
    Iff (∀ P Q, Entails R le P Q → Entails R le (comp R S P) (comp R S Q)) (Idempotent R S) :=
  Iff.trans (comp_left_iff_monotone law ord.respects S)
    (monotone_iff_idempotent law div dec ord S)

end Omega.AxisAffine
