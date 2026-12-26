/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.Basic

/-!
Omega original.

Idempotent words keep some axes and pin the others to constants. In a product the left word
decides on the axes it pins, so it absorbs the right word exactly when the right word keeps
every axis that the left word keeps.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord.Word

/-- A word is idempotent when its square is itself. -/
def Idempotent (P : Word) : Prop := Eq (P.comp P) P

/-- A word keeps an axis when its multiplier on that axis is one. -/
def Keeps (P : Word) (i : Axis) : Prop := Eq (P.mult.get i) .one

private theorem comp_eq_iff (P Q R : Word) :
    Iff (Eq (P.comp Q) R) (∀ i, Eq ((P.axis i).comp (Q.axis i)) (R.axis i)) :=
  Iff.intro
    (fun h i => (axis_comp P Q i).symm.trans (congrArg (fun S => axis S i) h))
    (fun h => ext (fun i => (axis_comp P Q i).trans (h i)))

/-- A word is idempotent exactly when each axis is the identity map or has multiplier zero. -/
theorem idempotent_iff (P : Word) :
    Iff P.Idempotent (∀ i, Or (Eq (P.axis i) AxisMap.unit) (Eq (P.mult.get i) .zero)) :=
  Iff.intro
    (fun h i => (AxisMap.comp_self_iff (P.axis i)).mp ((comp_eq_iff P P P).mp h i))
    (fun h => (comp_eq_iff P P P).mpr (fun i => (AxisMap.comp_self_iff (P.axis i)).mpr (h i)))

/-- An idempotent word keeps an axis exactly when it is the identity map there. -/
theorem keeps_iff_axis_eq_unit {P : Word} (hP : P.Idempotent) (i : Axis) :
    Iff (P.Keeps i) (Eq (P.axis i) AxisMap.unit) :=
  Iff.intro
    (fun keeps => Or.elim ((idempotent_iff P).mp hP i) (fun h => h)
      (fun h => False.elim (F4.zero_ne_one (h.symm.trans keeps))))
    (fun h => congrArg AxisMap.mult h)

/-- On each axis an idempotent word either keeps every value or sends every value to its
shift. -/
theorem keeps_or_pins {P : Word} (hP : P.Idempotent) (i : Axis) :
    Or (And (P.Keeps i) (∀ x, Eq ((P.act x).get i) (x.get i)))
      (And (Eq (P.mult.get i) .zero) (∀ x, Eq ((P.act x).get i) (P.shift.get i))) :=
  Or.elim ((idempotent_iff P).mp hP i)
    (fun h => Or.inl (And.intro (congrArg AxisMap.mult h) (fun x =>
      (get_act P x i).trans ((congrArg (fun f => AxisMap.act f (x.get i)) h).trans
        (AxisMap.act_unit (x.get i))))))
    (fun h => Or.inr (And.intro h (fun x =>
      (get_act P x i).trans (AxisMap.act_of_mult_zero (f := P.axis i) h (x.get i)))))

/-- A word absorbs a right factor exactly when, on every axis, the word has multiplier zero
or the right factor is the identity map. -/
theorem comp_eq_left_iff (P Q : Word) :
    Iff (Eq (P.comp Q) P)
      (∀ i, Or (Eq (P.mult.get i) .zero) (Eq (Q.axis i) AxisMap.unit)) :=
  Iff.intro
    (fun h i => (AxisMap.comp_eq_left_iff (P.axis i) (Q.axis i)).mp
      ((comp_eq_iff P Q P).mp h i))
    (fun h => (comp_eq_iff P Q P).mpr
      (fun i => (AxisMap.comp_eq_left_iff (P.axis i) (Q.axis i)).mpr (h i)))

/-- An idempotent word absorbs an idempotent right factor exactly when the right factor keeps
every axis that the word keeps. -/
theorem comp_eq_left_iff_keeps {P Q : Word} (hP : P.Idempotent) (hQ : Q.Idempotent) :
    Iff (Eq (P.comp Q) P) (∀ i, P.Keeps i → Q.Keeps i) :=
  Iff.intro
    (fun h i keeps => Or.elim ((comp_eq_left_iff P Q).mp h i)
      (fun hz => False.elim (F4.zero_ne_one (hz.symm.trans keeps)))
      (keeps_iff_axis_eq_unit hQ i).mpr)
    (fun h => (comp_eq_left_iff P Q).mpr (fun i =>
      Or.elim ((idempotent_iff P).mp hP i)
        (fun hu => Or.inr ((keeps_iff_axis_eq_unit hQ i).mp (h i (congrArg AxisMap.mult hu))))
        Or.inl))

private theorem const_zero_ne_one : Not (Eq Point.zero Point.one) :=
  fun h => F4.zero_ne_one (congrArg Point.first h)

/-- The absorption criterion fails without idempotence of the right factor: a nonzero
translation keeps every axis, but the identity word does not absorb it. -/
theorem absorption_needs_right_idempotent :
    Exists fun P : Word => Exists fun Q : Word => And P.Idempotent
      (And (∀ i, P.Keeps i → Q.Keeps i) (Not (Eq (P.comp Q) P))) :=
  Exists.intro unit (Exists.intro (mk .one .one) (And.intro (unit_comp unit)
    (And.intro (fun _ h => h) (fun h => const_zero_ne_one (congrArg shift h).symm))))

/-- The absorption criterion fails without idempotence of the left factor: multiplication by
`ω` keeps no axis, but it does not absorb the constant zero word. -/
theorem absorption_needs_left_idempotent :
    Exists fun P : Word => Exists fun Q : Word => And Q.Idempotent
      (And (∀ i, P.Keeps i → Q.Keeps i) (Not (Eq (P.comp Q) P))) :=
  have two_ne_one : Not (Eq F4.two F4.one) :=
    fun h => Bool.ne_false_of_eq_true (congrArg F4.high h).symm rfl
  have zero_ne_two : Not (Eq F4.zero F4.two) :=
    fun h => Bool.ne_false_of_eq_true (congrArg F4.high h) rfl
  Exists.intro (mk (.const .two) .zero) (Exists.intro (constant .zero) (And.intro rfl
    (And.intro
      (fun i h => False.elim (two_ne_one ((Point.get_const .two i).symm.trans h)))
      (fun h => zero_ne_two (congrArg (fun R => R.mult.first) h)))))

/-- An idempotent left word absorbs its own second occurrence in any product. -/
theorem comp_comp_self {P : Word} (hP : P.Idempotent) (Q : Word) :
    Eq ((P.comp Q).comp P) (P.comp Q) :=
  (comp_eq_iff (P.comp Q) P (P.comp Q)).mpr (fun i =>
    Eq.subst (motive := fun f => Eq (AxisMap.comp f (P.axis i)) f) (axis_comp P Q i).symm
      (AxisMap.comp_comp_self ((comp_eq_iff P P P).mp hP i) (Q.axis i)))

/-- A word is idempotent exactly when, as a left factor, it absorbs its own second occurrence
in every product. -/
theorem idempotent_iff_comp_comp_self (P : Word) :
    Iff P.Idempotent (∀ Q, Eq ((P.comp Q).comp P) (P.comp Q)) :=
  Iff.intro comp_comp_self (fun h =>
    (congrArg (fun R => Word.comp R P) (comp_unit P)).symm.trans ((h unit).trans (comp_unit P)))

/-- The product of two idempotent words is idempotent. -/
theorem Idempotent.comp {P Q : Word} (hP : P.Idempotent) (hQ : Q.Idempotent) :
    (P.comp Q).Idempotent :=
  (comp_assoc (P.comp Q) P Q).symm.trans
    ((congrArg (fun R => Word.comp R Q) (comp_comp_self hP Q)).trans
      ((comp_assoc P Q Q).trans (congrArg P.comp hQ)))

end Omega.ClosedWord.Word
