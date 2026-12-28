/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.Basic
public import OmegaMathlib.Logic.Function.Defs

/-!
Omega original.

Reversible affine maps and the order-three clocks singled out by bijective change records.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord

namespace AxisMap

/-- A nonzero slope permits inversion. -/
def IsReversible (f : AxisMap) : Prop := Not (Eq f.mult .zero)

/-- Invert the multiplier and scale the shift by its inverse. -/
def inv (f : AxisMap) : AxisMap := ⟨f.mult.inv, f.mult.inv.mul f.shift⟩

/-- The inverse cancels on the right. -/
theorem comp_inv {f : AxisMap} (hf : f.IsReversible) : Eq (f.comp f.inv) unit :=
  ext ((F4.mul_inv_iff f.mult).mpr hf)
    ((congrArg (fun t => F4.add t f.shift)
      ((F4.mul_assoc f.mult f.mult.inv f.shift).symm.trans
        (congrArg (fun t => F4.mul t f.shift) ((F4.mul_inv_iff f.mult).mpr hf)))).trans
      (F4.add_self f.shift))

/-- The inverse cancels on the left. -/
theorem inv_comp {f : AxisMap} (hf : f.IsReversible) : Eq (f.inv.comp f) unit :=
  ext ((F4.mul_comm f.mult.inv f.mult).trans ((F4.mul_inv_iff f.mult).mpr hf))
    (F4.add_self (f.mult.inv.mul f.shift))

/-- The inverse action recovers the input. -/
theorem act_inv {f : AxisMap} (hf : f.IsReversible) (x : F4) : Eq (f.inv.act (f.act x)) x :=
  (act_comp f.inv f x).symm.trans
    ((congrArg (fun g : AxisMap => g.act x) (inv_comp hf)).trans (act_unit x))

/-- The action undoes the inverse action. -/
theorem inv_act {f : AxisMap} (hf : f.IsReversible) (x : F4) : Eq (f.act (f.inv.act x)) x :=
  (act_comp f f.inv x).symm.trans
    ((congrArg (fun g : AxisMap => g.act x) (comp_inv hf)).trans (act_unit x))

/-- Add the input to its image in characteristic two. -/
def delta (f : AxisMap) (x : F4) : F4 := x.add (f.act x)

/-- The two slopes of order three. -/
def IsClock (f : AxisMap) : Prop := Or (Eq f.mult .two) (Eq f.mult .three)

/-- Eliminate a clock by its two possible slopes, leaving the shift free. -/
theorem IsClock.cases {f : AxisMap} (h : f.IsClock) {R : AxisMap → Prop}
    (two : ∀ b, R ⟨.two, b⟩) (three : ∀ b, R ⟨.three, b⟩) : R f :=
  Or.elim h
    (fun e => Eq.subst (motive := R) (ext e rfl : Eq f ⟨.two, f.shift⟩).symm (two f.shift))
    (fun e => Eq.subst (motive := R) (ext e rfl : Eq f ⟨.three, f.shift⟩).symm (three f.shift))

/-- Clock multipliers are nonzero. -/
theorem IsClock.reversible {f : AxisMap} (h : f.IsClock) : f.IsReversible :=
  h.cases (R := IsReversible) (fun _ => (F4.mul_inv_iff .two).mp rfl)
    (fun _ => (F4.mul_inv_iff .three).mp rfl)

/-- A reversible map acts bijectively. -/
theorem IsReversible.bijective {f : AxisMap} (h : f.IsReversible) : Function.Bijective f.act :=
  ⟨fun {x y} e => (act_inv h x).symm.trans ((congrArg f.inv.act e).trans (act_inv h y)),
    fun y => ⟨f.inv.act y, inv_act h y⟩⟩

/-- The change record has slope one plus the original slope. -/
theorem delta_eq (f : AxisMap) (x : F4) :
    Eq (f.delta x) (act ⟨F4.one.add f.mult, f.shift⟩ x) :=
  F4.eq_of_all₃ (f := fun a b x => delta ⟨a, b⟩ x)
    (g := fun a b x => act ⟨F4.one.add a, b⟩ x) rfl f.mult f.shift x

/-- A reversible map with surjective change record cannot have multiplier one. -/
theorem clock_of_surjective {f : AxisMap} (h : f.IsReversible)
    (s : Function.Surjective f.delta) : f.IsClock :=
  have exclude (e : Eq f.mult .one) : False :=
    have atShift (x : F4) : Eq (f.delta x) f.shift :=
      (delta_eq f x).trans (act_of_mult_zero (f := ⟨F4.one.add f.mult, f.shift⟩)
        (congrArg (F4.add .one) e) x)
    let ⟨x, hx⟩ := s .zero
    let ⟨y, hy⟩ := s .one
    F4.zero_ne_one (hx.symm.trans ((atShift x).trans ((atShift y).symm.trans hy)))
  F4.rec (motive := fun a => Eq f.mult a → f.IsClock)
    (fun e => False.elim (h e)) (fun e => False.elim (exclude e))
    Or.inl Or.inr f.mult rfl

/-- A clock is exactly a reversible map with bijective change record. -/
theorem isClock_iff_reversible_and_delta_bijective (f : AxisMap) :
    Iff f.IsClock (And f.IsReversible (Function.Bijective f.delta)) :=
  Iff.intro (fun h =>
    have rev : IsReversible ⟨F4.one.add f.mult, f.shift⟩ :=
      (IsClock.reversible (f := ⟨F4.one.add f.mult, f.shift⟩)
        (Or.elim h (fun e => Or.inr (congrArg (F4.add .one) e))
          (fun e => Or.inl (congrArg (F4.add .one) e))))
    ⟨h.reversible, fun {x y} e => rev.bijective.left
      ((delta_eq f x).symm.trans (e.trans (delta_eq f y))),
      fun y => (rev.bijective.right y).elim fun x e => ⟨x, (delta_eq f x).trans e⟩⟩)
    (fun h => clock_of_surjective h.left h.right.right)

/-- The centre of a clock with multiplier a and shift b is ab. -/
def clockCenter (f : AxisMap) : F4 := f.mult.mul f.shift

/-- The centre is fixed. -/
theorem act_clockCenter {f : AxisMap} (h : f.IsClock) :
    Eq (f.act f.clockCenter) f.clockCenter :=
  h.cases (R := fun g => Eq (g.act g.clockCenter) g.clockCenter)
    (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl)

/-- The change record separates every fixed point from the other points. -/
theorem eq_clockCenter_of_act_eq {f : AxisMap} (h : f.IsClock) {x : F4}
    (e : Eq (f.act x) x) : Eq x f.clockCenter :=
  have zero {y : F4} (a : Eq (f.act y) y) : Eq (f.delta y) .zero :=
    (congrArg (F4.add y) a).trans (F4.add_self y)
  ((isClock_iff_reversible_and_delta_bijective f).mp h).right.left
    ((zero e).trans (zero (act_clockCenter h)).symm)

/-- A clock squares to its inverse. -/
theorem comp_self_of_clock {f : AxisMap} (h : f.IsClock) : Eq (f.comp f) f.inv :=
  h.cases (R := fun g => Eq (g.comp g) g.inv)
    (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl)

/-- A third step returns to the identity. -/
theorem comp_cube_of_clock {f : AxisMap} (h : f.IsClock) : Eq ((f.comp f).comp f) unit :=
  (congrArg (fun g => comp g f) (comp_self_of_clock h)).trans (inv_comp h.reversible)

/-- A common fixed point makes the two maps linear in the same translated coordinates. -/
theorem clock_comm_iff_same_center {f g : AxisMap} (h : f.IsClock) (k : g.IsClock) :
    Iff (Eq (f.comp g) (g.comp f)) (Eq f.clockCenter g.clockCenter) :=
  let x := f.clockCenter
  have fx := act_clockCenter h
  have fg := act_comp f g x
  have gf := (act_comp g f x).trans (congrArg g.act fx)
  Iff.intro (fun e =>
    have fixed : Eq (f.act (g.act x)) (g.act x) :=
      fg.symm.trans ((congrArg (fun t => act t x) e).trans gf)
    eq_clockCenter_of_act_eq k (eq_clockCenter_of_act_eq h fixed))
    (fun e =>
      have gx := (congrArg g.act e).trans ((act_clockCenter k).trans e.symm)
      have agree := fg.trans (((congrArg f.act gx).trans fx).trans (gf.trans gx).symm)
      have m := F4.mul_comm f.mult g.mult
      have recover (t : AxisMap) : Eq ((t.act x).add (t.mult.mul x)) t.shift :=
        (congrArg (fun z => F4.add z (t.mult.mul x)) (F4.add_comm _ _)).trans
          (F4.add_add_self _ _)
      ext m ((recover (f.comp g)).symm.trans
        ((Eq.map₂ F4.add agree (congrArg (fun a => F4.mul a x) m)).trans (recover (g.comp f)))))

/-- Reversible maps are closed under composition. -/
theorem IsReversible.comp {f g : AxisMap} (h : f.IsReversible) (k : g.IsReversible) :
    (f.comp g).IsReversible :=
  fun e => Or.elim ((F4.mul_eq_zero_iff f.mult g.mult).mp e) h k

/-- The inverse of a reversible map is reversible. -/
theorem IsReversible.inv {f : AxisMap} (h : f.IsReversible) : f.inv.IsReversible :=
  fun e => F4.zero_ne_one ((F4.mul_zero _).symm.trans
    ((congrArg f.mult.mul e.symm).trans ((F4.mul_inv_iff f.mult).mpr h)))

end AxisMap

namespace Word

/-- Assemble independent affine maps on the three axes. -/
def ofAxes (f : Axis → AxisMap) : Word :=
  ⟨⟨(f .first).mult, (f .second).mult, (f .third).mult⟩,
    ⟨(f .first).shift, (f .second).shift, (f .third).shift⟩⟩

/-- Read an axis after assembly. -/
theorem axis_ofAxes (f : Axis → AxisMap) (i : Axis) : Eq ((ofAxes f).axis i) (f i) :=
  Axis.rec rfl rfl rfl i

/-- All three axis maps are reversible. -/
def IsReversible (P : Word) : Prop := ∀ i, (P.axis i).IsReversible

/-- Invert each axis separately. -/
def inv (P : Word) : Word := ofAxes (fun i => (P.axis i).inv)

/-- Inversion respects projection to an axis. -/
theorem axis_inv (P : Word) (i : Axis) : Eq (P.inv.axis i) (P.axis i).inv :=
  axis_ofAxes _ i

/-- The change recorded at a point. -/
def delta (P : Word) (x : Point) : Point := x.add (P.act x)

/-- Each axis is a three-cycle with a single fixed symbol. -/
def IsClock (P : Word) : Prop := ∀ i, (P.axis i).IsClock

/-- Every clock is reversible. -/
theorem IsClock.reversible {P : Word} (h : P.IsClock) : P.IsReversible :=
  fun i => (h i).reversible

/-- The centre formed from the three fixed symbols. -/
def clockCenter (P : Word) : Point := P.mult.mul P.shift

/-- Projection of the centre to an axis. -/
theorem get_clockCenter (P : Word) (i : Axis) :
    Eq (P.clockCenter.get i) (P.axis i).clockCenter := Axis.rec rfl rfl rfl i

/-- Projection of the change record to an axis. -/
theorem get_delta (P : Word) (x : Point) (i : Axis) :
    Eq ((P.delta x).get i) ((P.axis i).delta (x.get i)) := Axis.rec rfl rfl rfl i

/-- The simultaneous change record is bijective for a reversible word exactly when
each axis is a clock. -/
theorem isClock_iff_reversible_and_delta_bijective (P : Word) :
    Iff P.IsClock (And P.IsReversible (Function.Bijective P.delta)) :=
  Iff.intro (fun h =>
    have bij (i : Axis) :=
      ((AxisMap.isClock_iff_reversible_and_delta_bijective _).mp (h i)).right
    ⟨h.reversible, fun {x y} e => Point.ext (fun i => (bij i).left
      ((get_delta P x i).symm.trans ((congrArg (fun z => Point.get z i) e).trans
        (get_delta P y i)))),
      fun y =>
        let ⟨a, ha⟩ := (bij .first).right y.first
        let ⟨b, hb⟩ := (bij .second).right y.second
        let ⟨c, hc⟩ := (bij .third).right y.third
        ⟨⟨a, b, c⟩, Point.ext (Axis.rec ha hb hc)⟩⟩)
    (fun h i => AxisMap.clock_of_surjective (h.left i) (fun y =>
      let ⟨x, e⟩ := h.right.right (.const y)
      ⟨x.get i, (get_delta P x i).symm.trans ((congrArg (fun z => Point.get z i) e).trans
        (Point.get_const y i))⟩))

/-- The inverse cancels on the right. -/
theorem comp_inv {P : Word} (h : P.IsReversible) : Eq (P.comp P.inv) unit :=
  ext (Axis.rec (AxisMap.comp_inv (h .first))
    (AxisMap.comp_inv (h .second))
    (AxisMap.comp_inv (h .third)))

/-- The inverse cancels on the left. -/
theorem inv_comp {P : Word} (h : P.IsReversible) : Eq (P.inv.comp P) unit :=
  ext (Axis.rec (AxisMap.inv_comp (h .first))
    (AxisMap.inv_comp (h .second))
    (AxisMap.inv_comp (h .third)))

/-- Apply the inverse after the word. -/
theorem act_inv {P : Word} (h : P.IsReversible) (x : Point) : Eq (P.inv.act (P.act x)) x :=
  Point.ext (Axis.rec (AxisMap.act_inv (h .first) x.first)
    (AxisMap.act_inv (h .second) x.second)
    (AxisMap.act_inv (h .third) x.third))

/-- Apply the word after the inverse. -/
theorem inv_act {P : Word} (h : P.IsReversible) (x : Point) : Eq (P.act (P.inv.act x)) x :=
  Point.ext (Axis.rec (AxisMap.inv_act (h .first) x.first)
    (AxisMap.inv_act (h .second) x.second)
    (AxisMap.inv_act (h .third) x.third))

/-- A clock fixes its centre. -/
theorem act_clockCenter {P : Word} (h : P.IsClock) : Eq (P.act P.clockCenter) P.clockCenter :=
  Point.ext (Axis.rec (AxisMap.act_clockCenter (h .first))
    (AxisMap.act_clockCenter (h .second))
    (AxisMap.act_clockCenter (h .third)))

/-- The centre is the unique fixed point. -/
theorem eq_clockCenter_of_act_eq {P : Word} (h : P.IsClock) {x : Point}
    (e : Eq (P.act x) x) : Eq x P.clockCenter :=
  Point.ext (Axis.rec (AxisMap.eq_clockCenter_of_act_eq (h .first) (congrArg Point.first e))
    (AxisMap.eq_clockCenter_of_act_eq (h .second) (congrArg Point.second e))
    (AxisMap.eq_clockCenter_of_act_eq (h .third) (congrArg Point.third e)))

/-- A clock squares to its inverse. -/
theorem comp_self_of_clock {P : Word} (h : P.IsClock) : Eq (P.comp P) P.inv :=
  ext (Axis.rec (AxisMap.comp_self_of_clock (h .first))
    (AxisMap.comp_self_of_clock (h .second))
    (AxisMap.comp_self_of_clock (h .third)))

/-- Two forward steps are one backward step. -/
theorem act_sq {P : Word} (h : P.IsClock) (x : Point) : Eq (P.act (P.act x)) (P.inv.act x) :=
  (act_comp P P x).symm.trans (congrArg (fun R => act R x) (comp_self_of_clock h))

/-- Two backward steps are one forward step. -/
theorem inv_act_sq {P : Word} (h : P.IsClock) (x : Point) :
    Eq (P.inv.act (P.inv.act x)) (P.act x) :=
  (congrArg P.inv.act (act_sq h x).symm).trans (act_inv h.reversible (P.act x))

/-- The identity is reversible on every axis. -/
theorem reversible_unit : unit.IsReversible :=
  fun i e => F4.zero_ne_one (e.symm.trans (congrArg AxisMap.mult (axis_unit i)))

/-- Products of reversible words stay reversible. -/
theorem IsReversible.comp {P Q : Word} (h : P.IsReversible) (k : Q.IsReversible) :
    (P.comp Q).IsReversible :=
  fun i => Eq.subst (motive := AxisMap.IsReversible) (axis_comp P Q i).symm ((h i).comp (k i))

/-- Inverses of reversible words stay reversible. -/
theorem IsReversible.inv {P : Word} (h : P.IsReversible) : P.inv.IsReversible :=
  fun i => Eq.subst (motive := AxisMap.IsReversible) (axis_inv P i).symm (h i).inv

/-- Every clock cubed is the identity. -/
theorem comp_cube_of_clock {P : Word} (h : P.IsClock) : Eq ((P.comp P).comp P) unit :=
  (congrArg (fun Q => comp Q P) (comp_self_of_clock h)).trans (inv_comp h.reversible)

/-- The third step returns every point to its starting position. -/
theorem act_cube {P : Word} (h : P.IsClock) (x : Point) : Eq (P.act (P.act (P.act x))) x :=
  (act_sq h (P.act x)).trans (act_inv h.reversible x)

/-- Away from the centre the first return is at exactly three steps. -/
theorem three_cycle {P : Word} (h : P.IsClock) {x : Point} (hx : Not (Eq x P.clockCenter)) :
    And (Not (Eq (P.act x) x)) (And (Not (Eq (P.act (P.act x)) x))
      (Eq (P.act (P.act (P.act x))) x)) :=
  have ne : Not (Eq (P.act x) x) := fun e => hx (eq_clockCenter_of_act_eq h e)
  ⟨ne, fun e => ne ((congrArg P.act e).symm.trans (act_cube h x)), act_cube h x⟩

/-- Two clocks commute precisely when their unique fixed points agree. -/
theorem clock_comm_iff_same_center {P Q : Word} (h : P.IsClock) (k : Q.IsClock) :
    Iff (Eq (P.comp Q) (Q.comp P)) (Eq P.clockCenter Q.clockCenter) :=
  Iff.intro (fun e => Point.ext (fun i =>
    (get_clockCenter P i).trans (((AxisMap.clock_comm_iff_same_center (h i) (k i)).mp
      ((axis_comp P Q i).symm.trans ((congrArg (fun R => axis R i) e).trans
        (axis_comp Q P i)))).trans (get_clockCenter Q i).symm)))
    (fun e => ext (fun i =>
      (axis_comp P Q i).trans (((AxisMap.clock_comm_iff_same_center (h i) (k i)).mpr
        ((get_clockCenter P i).symm.trans ((congrArg (fun x => Point.get x i) e).trans
          (get_clockCenter Q i)))).trans (axis_comp Q P i).symm)))

end Word
end Omega.ClosedWord
