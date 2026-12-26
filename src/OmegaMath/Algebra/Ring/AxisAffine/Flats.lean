/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Ring.AxisAffine.Commute
public import OmegaMath.Data.FiniteIndex

/-!
Omega original.

The images of idempotent axiswise affine maps compared with coordinate flats, the sets given
by prescribing the values on some of the axes. The set of prescribed axes is a function to the
Booleans.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- A family of nonempty choices, one for every element of `ι`, has a choosing function. -/
def AxisChoice (ι : Type v) (B : Type w) : Prop :=
  ∀ r : ι → B → Prop, (∀ i, Exists (r i)) → Exists fun f : ι → B => ∀ i, r i (f i)

namespace FiniteIndex

private theorem elimZero : FiniteIndex Nat.zero → False :=
  FiniteIndex.rec (motive := fun n _ => Nat.rec (motive := fun _ => Prop) False (fun _ _ => True) n)
    True.intro (fun _ _ => True.intro)

private def Covers : (n : Nat) → (FiniteIndex n → Prop) → Prop :=
  Nat.rec (motive := fun n => (FiniteIndex n → Prop) → Prop) (fun _ => True)
    (fun n _ p => And (p .zero) (∀ j : FiniteIndex n, p j.succ))

private theorem of_covers {n : Nat} (i : FiniteIndex n) : ∀ p, Covers n p → p i :=
  FiniteIndex.rec (motive := fun n i => ∀ p, Covers n p → p i)
    (fun _ h => h.left) (fun _ _ _ h => h.right _) i

/-- The function on `n + 1` indices with first value `b` and the later values given by `f`. -/
def extend {B : Type w} {n : Nat} (b : B) (f : FiniteIndex n → B) (i : FiniteIndex n.succ) : B :=
  FiniteIndex.rec (motive := fun m _ => (FiniteIndex m.pred → B) → B)
    (fun _ => b) (fun j _ g => g j) i f

/-- Finitely many choices can be made at once. -/
theorem axisChoice (B : Type w) : ∀ n : Nat, AxisChoice (FiniteIndex n) B :=
  Nat.rec (motive := fun n => AxisChoice (FiniteIndex n) B)
    (fun _ _ => Exists.intro (fun i => False.elim (elimZero i))
      (fun i => False.elim (elimZero i)))
    (fun _ ih r h => Exists.elim (h .zero) (fun b hb =>
      Exists.elim (ih (fun i => r i.succ) (fun i => h i.succ)) (fun f hf =>
        Exists.intro (extend b f) (fun i =>
          of_covers i (fun i => r i (extend b f i)) (And.intro hb hf)))))

end FiniteIndex

/-- Choices over `ι` can be made when `ι` is a retract of a type over which they can. -/
theorem AxisChoice.of_retract {ι : Type v} {κ : Type x} {B : Type w} (h : AxisChoice κ B)
    (enter : ι → κ) (back : κ → ι) (same : ∀ i, Eq (back (enter i)) i) : AxisChoice ι B :=
  fun r hr => Exists.elim (h (fun k => r (back k)) (fun k => hr (back k))) (fun f hf =>
    Exists.intro (fun i => f (enter i)) (fun i =>
      Eq.subst (motive := fun j => r j (f (enter i))) (same i) (hf (enter i))))

namespace AxisAffine

variable {ι : Type v} {A : Type u} {relation : A → A → Prop} (R : RingOps A relation)

/-- The point `x` lies on the coordinate flat with the values `c` prescribed on the axes that
`J` marks as true. -/
def OnFlat (J : ι → Bool) (c x : ι → A) : Prop :=
  ∀ i, Eq (J i) .true → R.eqv (x i) (c i)

/-- The marking `J` separates zeros from ones: an entry marked true is zero, and an entry marked
false is one. -/
def Splits (a : ι → A) (J : ι → Bool) : Prop :=
  ∀ i, And (Eq (J i) .true → R.eqv (a i) R.zero) (Eq (J i) .false → R.eqv (a i) R.one)

/-- Every family of elements, each zero or one, has a Boolean marking that says which. This
holds when the ring has a Boolean zero test and when there are finitely many axes. -/
def ZeroOneMarked (ι : Type v) : Prop :=
  ∀ a : ι → A, (∀ i, Or (R.eqv (a i) R.zero) (R.eqv (a i) R.one)) → Exists (Splits R a)

/-- Taking the image is a bijection from the idempotent maps to the coordinate flats: every
such image is a flat, idempotent maps with the same image are equal, and every flat is such an
image. -/
def RangeBijOnFlats (ι : Type v) : Prop :=
  And (∀ P : AxisAffine ι A, Idempotent R P → Exists fun J : ι → Bool =>
      Exists fun c : ι → A => ∀ x, Iff (InRange R P x) (OnFlat R J c x))
    (And (∀ P Q : AxisAffine ι A, Idempotent R P → Idempotent R Q → SameRange R P Q →
        Same R P Q)
      (∀ (J : ι → Bool) (c : ι → A), Exists fun P : AxisAffine ι A =>
        And (Idempotent R P) (∀ x, Iff (InRange R P x) (OnFlat R J c x))))

/-- One of two elements, chosen by a Boolean: the first when it is false. -/
def select (no yes : A) (b : Bool) : A := Bool.rec (motive := fun _ => A) no yes b

/-- The map that pins the axes marked true to the values `c` and keeps the other axes. -/
def pin (J : ι → Bool) (c : ι → A) : AxisAffine ι A :=
  ⟨fun i => select R.one R.zero (J i), fun i => select R.zero (c i) (J i)⟩

private theorem boolCases {C : Prop} (b : Bool) (no : Eq b .false → C)
    (yes : Eq b .true → C) : C :=
  Bool.rec (motive := fun t => Eq b t → C) no yes b rfl

variable {R} (law : R.Laws)
include law

omit law in
/-- A Boolean zero test on the ring marks every family of zeros and ones. -/
theorem zeroOneMarked_of_test (test : A → Bool)
    (h : ∀ a, Iff (Eq (test a) .true) (R.eqv a R.zero)) (ι : Type v) : ZeroOneMarked R ι :=
  fun a ha => Exists.intro (fun i => test (a i)) (fun i => And.intro (h (a i)).mp
    (fun no => Or.elim (ha i)
      (fun zero => False.elim (Bool.ne_false_of_eq_true ((h (a i)).mpr zero) no)) id))

omit law in
/-- If a Boolean can be chosen on every axis at once, every family of zeros and ones is
marked. -/
theorem zeroOneMarked_of_axisChoice (choice : AxisChoice ι Bool) : ZeroOneMarked R ι :=
  fun a ha => choice (fun i b => And (Eq b .true → R.eqv (a i) R.zero)
      (Eq b .false → R.eqv (a i) R.one))
    (fun i => Or.elim (ha i)
      (fun zero => Exists.intro .true (And.intro (fun _ => zero)
        (fun h => False.elim (Bool.ne_false_of_eq_true rfl h))))
      (fun one => Exists.intro .false (And.intro
        (fun h => False.elim (Bool.ne_false_of_eq_true h rfl)) (fun _ => one))))

/-- If a marking separates the zeros and ones among the multipliers of an idempotent map, the
image of the map is the coordinate flat with its shift prescribed on the marked axes. -/
theorem mem_range_iff_onFlat {P : AxisAffine ι A} (hP : Idempotent R P) {J : ι → Bool}
    (split : Splits R P.mult J) (x : ι → A) :
    Iff (InRange R P x) (OnFlat R J P.shift x) :=
  have pinned (i : ι) (h : Eq (J i) .true) : R.eqv (act R P x i) (P.shift i) :=
    act_of_pin law ((split i).left h) x
  have kept (i : ι) (h : Eq (J i) .false) : R.eqv (act R P x i) (x i) :=
    have one := (split i).right h
    act_of_keep law one (law.symm_trans (law.trans (law.mul_right one _) (law.one_mul _))
      ((idempotent_iff law P).mp hP i).right) x
  Iff.trans (mem_range_act_iff law hP x) (Iff.intro
    (fun h i yes => law.symm_trans (h i) (pinned i yes))
    (fun h i => boolCases (J i) (kept i)
      (fun yes => law.trans_symm (pinned i yes) (h i yes))))

/-- When zero and one are the only idempotent elements, the image of an idempotent map consists of
the points with the value of the shift prescribed on every axis where the multiplier is zero.
The prescribed axes are given here by a predicate, so no Boolean marking is needed and any family
of axes is allowed. This is the half of `range_bijOn_axis_flats_iff_marked` that says that images
are flats, with a predicate in place of the Boolean function. Going back, from a set of axes to an
idempotent map, needs that function: hence the marking on the right of
`range_bijOn_axis_flats_iff_marked` and the premise `ZeroOneMarked` of
`range_bijOn_axis_flats_iff`. -/
theorem mem_range_iff_of_mult_zero (h : R.OnlyTrivialIdempotents) {P : AxisAffine ι A}
    (hP : Idempotent R P) (x : ι → A) : Iff (InRange R P x)
      (∀ i, R.eqv (P.mult i) R.zero → R.eqv (x i) (P.shift i)) :=
  Iff.trans (mem_range_act_iff law hP x) (Iff.intro
    (fun g i zero => law.symm_trans (g i) (act_of_pin law zero x))
    (fun g i => Or.elim (keeps_or_pins law h hP i) (fun keep => keep.right x)
      (fun pinned => law.trans_symm (pinned.right x) (g i pinned.left))))

/-- The multipliers of a pinning map are marked by the pinned axes. -/
theorem pin_splits (J : ι → Bool) (c : ι → A) : Splits R (pin R J c).mult J := fun _ =>
  And.intro
    (fun h => Eq.subst (motive := fun b : Bool =>
      R.eqv (select R.one R.zero b) R.zero) h.symm (law.refl _))
    (fun h => Eq.subst (motive := fun b : Bool =>
      R.eqv (select R.one R.zero b) R.one) h.symm (law.refl _))

/-- A pinning map is idempotent. -/
theorem pin_idempotent (J : ι → Bool) (c : ι → A) : Idempotent R (pin R J c) :=
  (idempotent_iff law _).mpr (fun i => Bool.rec
    (motive := fun b => And
      (R.eqv (R.mul (select R.one R.zero b) (select R.one R.zero b))
        (select R.one R.zero b))
      (R.eqv (R.mul (select R.one R.zero b) (select R.zero (c i) b)) R.zero))
    (And.intro law.isIdempotent_one (law.mul_zero _))
    (And.intro law.isIdempotent_zero (law.zero_mul _)) (J i))

/-- The image of a pinning map is the flat with the pinned values prescribed. -/
theorem mem_range_pin_iff (J : ι → Bool) (c x : ι → A) :
    Iff (InRange R (pin R J c) x) (OnFlat R J c x) :=
  have value (i : ι) (h : Eq (J i) .true) : R.eqv ((pin R J c).shift i) (c i) :=
    Eq.subst (motive := fun b : Bool =>
      R.eqv (select R.zero (c i) b) (c i)) h.symm (law.refl _)
  Iff.trans (mem_range_iff_onFlat law (pin_idempotent law J c) (pin_splits law J c) x)
    (Iff.intro (fun h i yes => law.trans (h i yes) (value i yes))
      (fun h i yes => law.trans_symm (h i yes) (value i yes)))

/-- Taking the image is a bijection from the idempotent maps to the coordinate flats exactly
when every family of idempotent elements, one on each axis, has a Boolean marking: a function
from the axes to the Booleans such that the entry is zero where it is true and one where it is
false. No premise on the ring or on the axes is needed. The right side is this marking property,
not only that zero and one are the only idempotent elements: it implies the latter when there is
an axis, and `range_bijOn_axis_flats_iff` gives the converse under the premise `ZeroOneMarked`.
The prescribed axes of a flat are given by a function to the Booleans. -/
theorem range_bijOn_axis_flats_iff_marked : Iff (RangeBijOnFlats R ι)
    (∀ a : ι → A, (∀ i, R.IsIdempotent (a i)) → Exists (Splits R a)) :=
  Iff.intro
    (fun h a ha =>
      let P : AxisAffine ι A := ⟨a, fun _ => R.zero⟩
      have hP : Idempotent R P :=
        (idempotent_iff law P).mpr (fun i => And.intro (ha i) (law.mul_zero (a i)))
      Exists.elim (h.left P hP) (fun J flat => Exists.elim flat (fun c hc =>
        have value (i : ι) (yes : Eq (J i) .true) : R.eqv R.zero (c i) :=
          (hc (fun _ => R.zero)).mp (Exists.intro (fun _ => R.zero) (act_zero law P)) i yes
        have entry (i : ι) (yes : Eq (J i) .true) : R.eqv (a i) (c i) :=
          (hc a).mp (Exists.intro (fun _ => R.one)
            (fun j => law.trans (act_one law P j) (law.add_zero (a j)))) i yes
        let y : ι → A := fun j => select R.one R.zero (J j)
        have onFlat : OnFlat R J c y := fun i yes =>
          Eq.subst (motive := fun b : Bool =>
            R.eqv (select R.one R.zero b) (c i)) yes.symm (value i yes)
        have fixed := (mem_range_act_iff law hP y).mp ((hc y).mpr onFlat)
        Exists.intro J (fun i => And.intro
          (fun yes => law.trans_symm (entry i yes) (value i yes))
          (fun no =>
            have at_one : R.eqv (R.add (R.mul (a i) R.one) R.zero) R.one :=
              Eq.subst (motive := fun b : Bool =>
                R.eqv (R.add (R.mul (a i) (select R.one R.zero b)) R.zero)
                  (select R.one R.zero b)) no (fixed i)
            law.symm_trans (law.trans (law.add_zero _) (law.mul_one _)) at_one)))))
    (fun h => And.intro
      (fun P hP => Exists.elim (h P.mult (fun i => ((idempotent_iff law P).mp hP i).left))
        (fun J split => Exists.intro J (Exists.intro P.shift
          (mem_range_iff_onFlat law hP split))))
      (And.intro
        (fun P Q hP hQ same i =>
          have trivial : R.OnlyTrivialIdempotents := fun e he =>
            Exists.elim (h (fun _ => e) (fun _ => he)) (fun J split =>
              boolCases (J i) (fun no => Or.inr ((split i).right no))
                (fun yes => Or.inl ((split i).left yes)))
          (central_idempotents_tfae law (Nonempty.intro i)).left.mp
            (law.centralIdempotents_of_onlyTrivial trivial) P Q hP hQ same i)
        (fun J c => Exists.intro (pin R J c) (And.intro (pin_idempotent law J c)
          (mem_range_pin_iff law J c)))))

/-- Taking the image is a bijection from the idempotent maps to the coordinate flats exactly
when zero and one are the only idempotent elements of the ring. Two narrowings: the prescribed
axes of a flat are given by a function to the Booleans, not by an arbitrary set, and the family
of axes must allow a Boolean marking of zeros and ones. The marking exists when the ring has a
Boolean zero test and when there are finitely many axes. -/
theorem range_bijOn_axis_flats_iff (axis : Nonempty ι) (marked : ZeroOneMarked R ι) :
    Iff (RangeBijOnFlats R ι) R.OnlyTrivialIdempotents :=
  Iff.trans (range_bijOn_axis_flats_iff_marked law) (Iff.intro
    (fun h e he => axis.elim (fun i =>
      Exists.elim (h (fun _ => e) (fun _ => he)) (fun J split =>
        boolCases (J i) (fun no => Or.inr ((split i).right no))
          (fun yes => Or.inl ((split i).left yes)))))
    (fun h a ha => marked a (fun i => h (a i) (ha i))))

end AxisAffine
end Omega
