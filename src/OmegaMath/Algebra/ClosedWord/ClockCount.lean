/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.ClockPair
public import OmegaMath.Algebra.Ring.AxisAffine.WordCount

/-!
Omega original.

Numbers of reversible words, clocks and ordered commuting pairs. Count the allowable
multipliers, then the shifts, and take independent choices on the three axes.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord

open FiniteCount

/-- The three independent symbols give 64 points. -/
theorem Point.hasCard : HasCard (Eq (α := Point)) 64 :=
  HasCount.image eqEquivalence (HasCard.functions eqEquivalence Axis.hasNumbering F4.hasCard)
    (fun f => Point.mk (f .first) (f .second) (f .third)) (fun _ _ => True.intro)
    (fun _ _ _ _ e => Point.ext (Axis.rec (e .first) (e .second) (e .third)))
    (fun _ _ _ _ e => Axis.rec (congrArg Point.first e) (congrArg Point.second e)
      (congrArg Point.third e))
    (fun x _ => ⟨x.get, True.intro, rfl⟩)

namespace AxisMap

private theorem count_by_slope {S : F4 → Prop} {n : Nat} (h : HasCount Eq S n) :
    HasCount Eq (fun f : AxisMap => S f.mult) (Nat.mul n 4) :=
  HasCount.image eqEquivalence (HasCount.prod eqEquivalence eqEquivalence h F4.hasCard
    (fun _ _ e => Eq.subst (motive := S) e))
    (fun p => mk p.fst p.snd) (fun _ p => p.left)
    (fun _ _ _ _ e => ext e.left e.right)
    (fun _ _ _ _ e => ⟨congrArg mult e, congrArg shift e⟩)
    (fun f p => ⟨⟨f.mult, f.shift⟩, ⟨p, True.intro⟩, rfl⟩)

private theorem single (a : F4) : HasCount Eq (fun b => Eq b a) 1 :=
  hasCount_one a rfl (fun _ h => h)

private theorem slopes : HasCount Eq (fun a : F4 => Or (Eq a .two) (Eq a .three)) 2 :=
  (single .two).union (single .three) (fun _ _ h k e =>
    Bool.ne_false_of_eq_true (congrArg F4.low (h.symm.trans (e.trans k))) rfl)

/-- The nonzero field elements parameterize the reversible slopes. -/
theorem hasCount_nonzero : HasCount Eq (fun a : F4 => Not (Eq a .zero)) 3 :=
  ((single .one).union slopes (fun _ _ h k e =>
    have high : Eq (F4.high .one) .true :=
      (congrArg F4.high (h.symm.trans e)).trans
        (Or.elim k (fun q => congrArg F4.high q) (fun q => congrArg F4.high q))
    Bool.ne_false_of_eq_true high rfl)).congr (fun a =>
      Iff.intro (Or.rec (fun e z => F4.zero_ne_one (z.symm.trans e))
        (fun k => IsClock.reversible (f := ⟨a, .zero⟩) k))
        (F4.rec (motive := fun a => Not (Eq a .zero) →
          Or (Eq a .one) (Or (Eq a .two) (Eq a .three)))
          (fun h => False.elim (h rfl)) (fun _ => Or.inl rfl)
          (fun _ => Or.inr (Or.inl rfl)) (fun _ => Or.inr (Or.inr rfl)) a))

/-- Three nonzero multipliers and four shifts. -/
theorem hasCount_reversible : HasCount Eq IsReversible 12 :=
  count_by_slope hasCount_nonzero

/-- Two clock multipliers and four shifts. -/
theorem hasCount_clock : HasCount Eq IsClock 8 := count_by_slope slopes

end AxisMap

namespace Word

private theorem count_axes {S : AxisMap → Prop} {n : Nat} (h : HasCount Eq S n) :
    HasCount Eq (fun P : Word => ∀ i, S (P.axis i)) (Nat.pow n 3) :=
  HasCount.image eqEquivalence (HasCount.functions_eq eqEquivalence Axis.hasNumbering h
    (fun _ _ e => Eq.subst (motive := S) e)) ofAxes
    (fun f p i => Eq.subst (motive := S) (axis_ofAxes f i).symm (p i))
    (fun f g _ _ e => ext (fun i => (axis_ofAxes f i).trans
      ((e i).trans (axis_ofAxes g i).symm)))
    (fun f g _ _ e i => (axis_ofAxes f i).symm.trans
      ((congrArg (fun P => axis P i) e).trans (axis_ofAxes g i)))
    (fun P p => ⟨P.axis, p, rfl⟩)

/-- There are 1728 reversible words. -/
theorem hasCount_reversible : HasCount Eq IsReversible 1728 :=
  count_axes AxisMap.hasCount_reversible

/-- Exactly 512 words are complete mappings. -/
theorem hasCount_clock : HasCount Eq IsClock 512 := count_axes AxisMap.hasCount_clock

/-- Multiplier and shift are independent points. -/
theorem hasCard : HasCard (Eq (α := Word)) 4096 :=
  HasCount.image eqEquivalence
    (HasCard.prod eqEquivalence eqEquivalence Point.hasCard Point.hasCard)
    (fun p => mk p.fst p.snd) (fun _ _ => True.intro)
    (fun _ _ _ _ e => Eq.map₂ mk e.left e.right)
    (fun _ _ _ _ e => ⟨congrArg mult e, congrArg shift e⟩)
    (fun P _ => ⟨⟨P.mult, P.shift⟩, True.intro, rfl⟩)

/-- The pointed correspondence counts all ordered commuting clock pairs. -/
theorem hasCount_commutingPair : HasCount Eq IsCommutingPair 4096 :=
  let K := mk (.const .two) .zero
  have h : K.IsClock := fun i => Or.inl (Point.get_const .two i)
  HasCount.image eqEquivalence hasCard K.toCommutingPair
    (fun T _ => toCommutingPair_valid h T) (fun _ _ _ _ => congrArg K.toCommutingPair)
    (fun S T _ _ e => (fromPair_toPair h S).symm.trans
      ((congrArg K.fromCommutingPair e).trans (fromPair_toPair h T)))
    (fun p hp => ⟨K.fromCommutingPair p, True.intro, (toPair_fromPair h hp).symm⟩)

end Word
end Omega.ClosedWord
