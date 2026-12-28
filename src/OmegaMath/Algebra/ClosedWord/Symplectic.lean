/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.Clock

/-!
Omega original.

The determinant on the two bits of a field element and the sum of the three determinants
on points. Every nonzero multiplier permutes the three nonzero elements of its axis, so the
linear part of each reversible word preserves the form.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord

/-- The determinant of the high and low bits of two field elements. -/
def sympAxis (x y : F4) : F2 :=
  ((F2.ofBool x.high).mul (F2.ofBool y.low)).add ((F2.ofBool x.low).mul (F2.ofBool y.high))

/-- The determinant of two equal columns vanishes. -/
theorem sympAxis_self (x : F4) : Eq (sympAxis x x) .zero := F4.rec rfl rfl rfl rfl x

/-- A zero second column gives determinant zero. -/
theorem sympAxis_zero_right (x : F4) : Eq (sympAxis x .zero) .zero :=
  F4.rec rfl rfl rfl rfl x

/-- The determinant vanishes exactly when a column vanishes or the columns agree. -/
theorem sympAxis_eq_zero_iff (x y : F4) :
    Iff (Eq (sympAxis x y) .zero) (Or (Eq x .zero) (Or (Eq y .zero) (Eq x y))) :=
  have no {p : Prop} (h : Eq F2.one F2.zero) : p := False.elim (F2.zero_ne_one h.symm)
  Iff.intro
    (F4.rec (motive := fun x => ∀ y, Eq (sympAxis x y) .zero →
      Or (Eq x .zero) (Or (Eq y .zero) (Eq x y)))
      (fun _ _ => Or.inl rfl)
      (F4.rec (fun _ => Or.inr (Or.inl rfl)) (fun _ => Or.inr (Or.inr rfl)) no no)
      (F4.rec (fun _ => Or.inr (Or.inl rfl)) no (fun _ => Or.inr (Or.inr rfl)) no)
      (F4.rec (fun _ => Or.inr (Or.inl rfl)) no no (fun _ => Or.inr (Or.inr rfl))) x y)
    (Or.rec (fun h => congrArg (fun a => sympAxis a y) h)
      (Or.rec (fun h => (congrArg (sympAxis x) h).trans (sympAxis_zero_right x))
        (fun h => (congrArg (sympAxis x) h.symm).trans (sympAxis_self x))))

/-- In characteristic two, interchanging the columns preserves the determinant. -/
theorem sympAxis_comm (x y : F4) : Eq (sympAxis x y) (sympAxis y x) :=
  (Eq.map₂ F2.add (F2.mul_comm _ _) (F2.mul_comm _ _)).trans (F2.add_comm _ _)

/-- The determinant is additive in its first column. -/
theorem sympAxis_add_left (x y z : F4) :
    Eq (sympAxis (x.add y) z) ((sympAxis x z).add (sympAxis y z)) :=
  let test := fun a b c => F2.beq (sympAxis (F4.add a b) c)
    ((sympAxis a c).add (sympAxis b c))
  have h : Eq (F4.all (fun a => F4.all (fun b => F4.all (test a b)))) .true := rfl
  have hx := (F4.all_eq_true_iff _).mp h x
  have hy := (F4.all_eq_true_iff _).mp hx y
  (F2.beq_eq_true_iff _ _).mp ((F4.all_eq_true_iff _).mp hy z)

/-- Only the zero column pairs to zero with every column. -/
theorem sympAxis_nondegenerate {x : F4} (h : ∀ y, Eq (sympAxis x y) .zero) : Eq x .zero :=
  F4.rec (motive := fun x => (∀ y, Eq (sympAxis x y) .zero) → Eq x .zero)
    (fun _ => rfl) (fun e => False.elim (F2.zero_ne_one (e .two).symm))
    (fun e => False.elim (F2.zero_ne_one (e .one).symm))
    (fun e => False.elim (F2.zero_ne_one (e .one).symm)) x h

/-- A common nonzero multiplier preserves the determinant. -/
theorem sympAxis_mul {a : F4} (ha : Not (Eq a .zero)) (x y : F4) :
    Eq (sympAxis (a.mul x) (a.mul y)) (sympAxis x y) :=
  let test := fun b u v => F2.beq (sympAxis (F4.mul b u) (F4.mul b v)) (sympAxis u v)
  have h : Eq (F4.all (fun u => F4.all (test a u))) .true :=
    F4.rec (motive := fun b => Not (Eq b .zero) → Eq (F4.all (fun u => F4.all (test b u))) .true)
      (fun e => False.elim (e rfl)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) a ha
  have hx := (F4.all_eq_true_iff _).mp h x
  (F2.beq_eq_true_iff _ _).mp ((F4.all_eq_true_iff _).mp hx y)

/-- The direct sum of the three axis forms. -/
def sympPoint (x y : Point) : F2 :=
  ((sympAxis x.first y.first).add (sympAxis x.second y.second)).add (sympAxis x.third y.third)

/-- The form on points is alternating. -/
theorem sympPoint_self (x : Point) : Eq (sympPoint x x) .zero :=
  Eq.map₂ F2.add (Eq.map₂ F2.add (sympAxis_self x.first) (sympAxis_self x.second))
    (sympAxis_self x.third)

/-- The form on points is symmetric in characteristic two. -/
theorem sympPoint_comm (x y : Point) : Eq (sympPoint x y) (sympPoint y x) :=
  Eq.map₂ F2.add (Eq.map₂ F2.add (sympAxis_comm x.first y.first)
    (sympAxis_comm x.second y.second)) (sympAxis_comm x.third y.third)

/-- The form is additive in its first argument. -/
theorem sympPoint_add_left (x y z : Point) :
    Eq (sympPoint (x.add y) z) ((sympPoint x z).add (sympPoint y z)) :=
  have swap (a b c d : F2) : Eq ((a.add b).add (c.add d)) ((a.add c).add (b.add d)) :=
    F2.ringLaws.add_add_add_comm a b c d
  have firstTwo := (Eq.map₂ F2.add (sympAxis_add_left x.first y.first z.first)
    (sympAxis_add_left x.second y.second z.second)).trans (swap _ _ _ _)
  (Eq.map₂ F2.add firstTwo (sympAxis_add_left x.third y.third z.third)).trans (swap _ _ _ _)

/-- The form is additive in its second argument. -/
theorem sympPoint_add_right (x y z : Point) :
    Eq (sympPoint x (y.add z)) ((sympPoint x y).add (sympPoint x z)) :=
  (sympPoint_comm x (y.add z)).trans ((sympPoint_add_left y z x).trans
    (Eq.map₂ F2.add (sympPoint_comm y x) (sympPoint_comm z x)))

/-- Scaling the first argument by a binary scalar scales the form by that scalar. -/
theorem sympPoint_smul_left (a : F2) (x y : Point) :
    Eq (sympPoint ((Point.const (F4.ofF2 a)).mul x) y) (a.mul (sympPoint x y)) :=
  F2.rec rfl rfl a

/-- Scaling the second argument by a binary scalar scales the form by that scalar. -/
theorem sympPoint_smul_right (a : F2) (x y : Point) :
    Eq (sympPoint x ((Point.const (F4.ofF2 a)).mul y)) (a.mul (sympPoint x y)) :=
  (sympPoint_comm x _).trans ((sympPoint_smul_left a y x).trans
    (congrArg a.mul (sympPoint_comm y x)))

/-- Testing one axis at a time detects every nonzero point. -/
theorem sympPoint_nondegenerate {x : Point} (h : ∀ y, Eq (sympPoint x y) .zero) :
    Eq x .zero :=
  have left (y : Point) : Eq (sympPoint y x) .zero := (sympPoint_comm y x).trans (h y)
  have drop {a : F2} (e : Eq (a.add .zero) .zero) : Eq a .zero :=
    (F2.add_zero a).symm.trans e
  Point.ext (Axis.rec
    (sympAxis_nondegenerate (x := x.first) (fun y =>
      (sympAxis_comm x.first y).trans (drop (drop (left ⟨y, .zero, .zero⟩)))))
    (sympAxis_nondegenerate (x := x.second) (fun y =>
      (sympAxis_comm x.second y).trans (drop (left ⟨.zero, y, .zero⟩))))
    (sympAxis_nondegenerate (x := x.third) (fun y =>
      (sympAxis_comm x.third y).trans (left ⟨.zero, .zero, y⟩))))

namespace Word

/-- The linear part of an affine word, with the shift omitted. -/
def linearPart (P : Word) (x : Point) : Point := P.mult.mul x

/-- The linear part of every reversible word preserves the symplectic form. -/
theorem sympPoint_linearPart {P : Word} (hP : P.IsReversible) (x y : Point) :
    Eq (sympPoint (P.linearPart x) (P.linearPart y)) (sympPoint x y) :=
  Eq.map₂ F2.add (Eq.map₂ F2.add (sympAxis_mul (hP .first) x.first y.first)
    (sympAxis_mul (hP .second) x.second y.second)) (sympAxis_mul (hP .third) x.third y.third)

end Word
end Omega.ClosedWord
