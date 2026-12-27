/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.Bool
public import OmegaMath.Algebra.ClosedWord.Complement
public import OmegaMath.Algebra.Ring.AxisAffine.Entailment
public import OmegaMath.Algebra.Ring.AxisAffine.WordCount
public import OmegaMath.Algebra.SmallField.Field

/-!
Omega original.

Entailment between closed words: `H` entails `K` when, for every six-bit state, the output of `H`
is bitwise at most the output of `K`. Multiplication by any word on the right preserves
entailment. Multiplication by a word on the left preserves it exactly when the word is
idempotent, which holds for 125 of the 4096 words.
-/

noncomputable section

@[expose] public section

namespace Omega

open FiniteCount

namespace F4

/-- Bitwise order: every bit set in `a` is set in `b`. -/
def Le (a b : F4) : Prop :=
  And (Eq a.high .true → Eq b.high .true) (Eq a.low .true → Eq b.low .true)

/-- An element is bitwise at most `b` exactly when its bitwise "and" with `b` changes
nothing. -/
theorem le_iff_meet_eq (a b : F4) : Iff (a.Le b) (Eq (a.meet b) a) :=
  Iff.intro
    (fun h => (Eq.map₂ ofBits (Bool.and_eq_left_iff_imp.mpr h.left)
      (Bool.and_eq_left_iff_imp.mpr h.right)).trans (ofBits_high_low a))
    (fun h => And.intro
      (Bool.and_eq_left_iff_imp.mp ((high_ofBits _ _).symm.trans (congrArg high h)))
      (Bool.and_eq_left_iff_imp.mp ((low_ofBits _ _).symm.trans (congrArg low h))))

/-- The bitwise order is reflexive. -/
theorem Le.refl (a : F4) : a.Le a := And.intro (fun h => h) (fun h => h)

/-- The bitwise order is transitive. -/
theorem Le.trans {a b c : F4} (h : a.Le b) (g : b.Le c) : a.Le c :=
  And.intro (fun x => g.left (h.left x)) (fun x => g.right (h.right x))

/-- The bitwise order is antisymmetric. -/
theorem Le.antisymm {a b : F4} (h : a.Le b) (g : b.Le a) : Eq a b :=
  (ofBits_high_low a).symm.trans ((Eq.map₂ ofBits
    (Bool.eq_iff_iff.mpr (Iff.intro h.left g.left))
    (Bool.eq_iff_iff.mpr (Iff.intro h.right g.right))).trans (ofBits_high_low b))

/-- The field with four elements is a division ring. -/
theorem isDivision : ring.toRingOps.IsDivision :=
  And.intro (fun h => zero_ne_one h.symm)
    (fun a h => Exists.intro a.inv ((mul_comm a.inv a).trans ((mul_inv_iff a).mpr h)))

/-- On every axis the bitwise order has the least value zero and the greatest value three. -/
theorem boundedOrder (ι : Type v) : AxisAffine.BoundedOrder (ι := ι) ring.toRingOps
    (fun _ => Le) (fun _ => .zero) (fun _ => .three) where
  respects := fun _ _ _ _ _ h g => Eq.subst (motive := fun t => Le _ _ → Le t _) h
    (Eq.subst (motive := fun t => Le _ _ → Le _ t) g (fun le => le))
  refl := fun _ => Le.refl
  antisymm := fun _ _ _ => Le.antisymm
  low_le := fun _ _ => And.intro (fun h => False.elim (Bool.ne_false_of_eq_true h rfl))
    (fun h => False.elim (Bool.ne_false_of_eq_true h rfl))
  le_high := fun _ _ => And.intro (fun _ => rfl) (fun _ => rfl)
  low_ne_high := fun _ h => Bool.ne_false_of_eq_true rfl (congrArg high h).symm

end F4

namespace ClosedWord

/-- Bitwise order on six-bit words, compared on each axis. -/
def Point.Le (x y : Point) : Prop := ∀ i, (x.get i).Le (y.get i)

/-- A six-bit word is bitwise at most `y` exactly when its bitwise "and" with `y` changes
nothing. -/
theorem Point.le_iff_meet_eq (x y : Point) : Iff (x.Le y) (Eq (x.meet y) x) :=
  Iff.intro
    (fun h => ext (fun i => (get_map₂ F4.meet x y i).trans ((F4.le_iff_meet_eq _ _).mp (h i))))
    (fun h i => (F4.le_iff_meet_eq _ _).mpr
      ((get_map₂ F4.meet x y i).symm.trans (congrArg (fun z => get z i) h)))

namespace Word

/-- The word `H` entails the word `K` when, for every state, the output of `H` is bitwise at most
the output of `K`. -/
def Entails (H K : Word) : Prop := ∀ x, (H.act x).Le (K.act x)

/-- Every word entails itself. -/
theorem Entails.refl (H : Word) : H.Entails H := fun _ _ => F4.Le.refl _

/-- Entailment is transitive. -/
theorem Entails.trans {H K L : Word} (h : H.Entails K) (g : K.Entails L) : H.Entails L :=
  fun x i => (h x i).trans (g x i)

/-- Words that entail each other are equal. -/
theorem Entails.antisymm {H K : Word} (h : H.Entails K) (g : K.Entails H) : Eq H K :=
  (eq_iff_act H K).mpr (fun x => Point.ext (fun i => (h x i).antisymm (g x i)))

/-- One constant word entails another exactly when its value is bitwise at most the other
value. -/
theorem entails_constant_iff (x y : Point) : Iff ((constant x).Entails (constant y)) (x.Le y) :=
  have value (c z : Point) : Eq ((constant c).act z) c :=
    Point.ext (Axis.rec rfl rfl rfl)
  Iff.intro
    (fun h => Eq.subst (motive := fun t => Point.Le t y) (value x x)
      (Eq.subst (motive := fun t => Point.Le _ t) (value y x) (h x)))
    (fun h z => Eq.subst (motive := fun t => Point.Le t _) (value x z).symm
      (Eq.subst (motive := fun t => Point.Le x t) (value y z).symm h))

/-- **Multiplication by any word on the right preserves entailment.** -/
theorem Entails.comp_right {H K : Word} (h : H.Entails K) (S : Word) :
    (H.comp S).Entails (K.comp S) :=
  fun x => Eq.subst (motive := fun t => Point.Le t _) (act_comp H S x).symm
    (Eq.subst (motive := fun t => Point.Le _ t) (act_comp K S x).symm (h (S.act x)))

/-- Whatever bounded order is chosen on each axis, a word preserves the order on states exactly
when it is idempotent. -/
theorem monotone_iff_idempotent_of_bounded {le : Axis → F4 → F4 → Prop} {low high : Axis → F4}
    (ord : AxisAffine.BoundedOrder F4.ring.toRingOps le low high) (S : Word) :
    Iff (∀ x y : Point, (∀ i, le i (x.get i) (y.get i)) →
      ∀ i, le i ((S.act x).get i) ((S.act y).get i)) S.Idempotent :=
  Iff.trans
    (Iff.intro
      (fun h x y hxy =>
        have out := h (.ofFun x) (.ofFun y)
          (Axis.rec (hxy .first) (hxy .second) (hxy .third))
        Axis.rec (out .first) (out .second) (out .third))
      (fun h x y hxy =>
        have out := h x.get y.get hxy
        Axis.rec (out .first) (out .second) (out .third)))
    (Iff.trans (AxisAffine.monotone_iff_idempotent F4.toRingLaws F4.isDivision F4.decidableZero
      ord S.toAxisAffine) (idempotent_toAxisAffine_iff S))

/-- **A word preserves the bitwise order on states exactly when it is idempotent.** -/
theorem monotone_iff_idempotent (S : Word) :
    Iff (∀ x y : Point, x.Le y → (S.act x).Le (S.act y)) S.Idempotent :=
  monotone_iff_idempotent_of_bounded (F4.boundedOrder Axis) S

/-- Let a relation between words compare constant words by an order on their values, given by a
bounded order on each axis. A word whose multiplication on the left preserves the relation is
then idempotent. No such relation therefore admits more left factors than entailment does. -/
theorem idempotent_of_comp_left {le : Axis → F4 → F4 → Prop} {low high : Axis → F4}
    (ord : AxisAffine.BoundedOrder F4.ring.toRingOps le low high) {E : Word → Word → Prop}
    (constants : ∀ x y, Iff (E (constant x) (constant y)) (∀ i, le i (x.get i) (y.get i)))
    {S : Word} (h : ∀ H K, E H K → E (S.comp H) (S.comp K)) : S.Idempotent :=
  (monotone_iff_idempotent_of_bounded ord S).mp (fun x y hxy => (constants _ _).mp
    (Eq.subst (motive := fun t => E t (constant (S.act y))) (comp_constant S x)
      (Eq.subst (motive := fun t => E (S.comp (constant x)) t) (comp_constant S y)
        (h _ _ ((constants x y).mpr hxy)))))

/-- **Multiplication by a word on the left preserves entailment exactly when the word is
idempotent.** -/
theorem comp_left_iff_idempotent (S : Word) :
    Iff (∀ H K : Word, H.Entails K → (S.comp H).Entails (S.comp K)) S.Idempotent :=
  Iff.intro (idempotent_of_comp_left (F4.boundedOrder Axis) entails_constant_iff)
    (fun idem H K h x => Eq.subst (motive := fun t => Point.Le t _) (act_comp S H x).symm
      (Eq.subst (motive := fun t => Point.Le _ t) (act_comp S K x).symm
        ((monotone_iff_idempotent S).mpr idem _ _ (h x))))

/-- **Exactly 125 words preserve entailment by multiplication on the left.** -/
theorem hasCount_comp_left : HasCount (Eq (α := Word))
    (fun S => ∀ H K : Word, H.Entails K → (S.comp H).Entails (S.comp K)) 125 :=
  hasCount_idempotent.congr (fun S => Iff.symm (comp_left_iff_idempotent S))

end Word
end ClosedWord
end Omega
