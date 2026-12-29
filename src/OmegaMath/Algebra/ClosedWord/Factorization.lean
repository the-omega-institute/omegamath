/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.Bool
public import OmegaMath.Algebra.ClosedWord.ClockCount

/-!
Omega original.

On a constant axis put the entire map in the idempotent factor, and on every other
axis put it in the reversible factor. These two factors commute.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord

open FiniteCount

namespace AxisMap

/-- Retain the permutation axes and replace constant maps by the identity. -/
def reversiblePart (f : AxisMap) : AxisMap :=
  Bool.rec (motive := fun _ => AxisMap) f unit (F4.beq f.mult .zero)

/-- Retain constant maps and replace permutations by the identity. -/
def idempotentPart (f : AxisMap) : AxisMap :=
  Bool.rec (motive := fun _ => AxisMap) unit f (F4.beq f.mult .zero)

private theorem split (f : AxisMap) :
    Or (And (Eq f.mult .zero) (And (Eq f.reversiblePart unit) (Eq f.idempotentPart f)))
      (And f.IsReversible (And (Eq f.reversiblePart f) (Eq f.idempotentPart unit))) :=
  (Bool.eq_false_or_eq_true (F4.beq f.mult .zero)).elim
    (fun h => Or.inl ⟨(F4.beq_eq_true_iff _ _).mp h,
      congrArg (Bool.rec (motive := fun _ => AxisMap) f unit) h,
      congrArg (Bool.rec (motive := fun _ => AxisMap) unit f) h⟩)
    (fun h => Or.inr ⟨fun e => Bool.ne_false_of_eq_true ((F4.beq_eq_true_iff _ _).mpr e) h,
      congrArg (Bool.rec (motive := fun _ => AxisMap) f unit) h,
      congrArg (Bool.rec (motive := fun _ => AxisMap) unit f) h⟩)

/-- The axis factors commute and recover the given map in either order. -/
theorem factorization (f : AxisMap) :
    And f.reversiblePart.IsReversible
      (And (Eq (f.idempotentPart.comp f.idempotentPart) f.idempotentPart)
        (And (Eq f (f.reversiblePart.comp f.idempotentPart))
          (Eq f (f.idempotentPart.comp f.reversiblePart)))) :=
  (split f).elim (fun h =>
    let a := h.right.left
    let b := h.right.right
    ⟨fun e => F4.zero_ne_one (e.symm.trans (congrArg mult a)),
      (comp_self_iff _).mpr (Or.inr ((congrArg mult b).trans h.left)),
      ((Eq.map₂ comp a b).trans (unit_comp f)).symm,
      ((Eq.map₂ comp b a).trans (comp_unit f)).symm⟩)
    (fun h =>
      let a := h.right.left
      let b := h.right.right
      ⟨fun e => h.left ((congrArg mult a).symm.trans e), (comp_self_iff _).mpr (Or.inl b),
        ((Eq.map₂ comp a b).trans (comp_unit f)).symm,
        ((Eq.map₂ comp b a).trans (unit_comp f)).symm⟩)

/-- A reversible axis map has order dividing six. -/
theorem comp_six_of_reversible {f : AxisMap} (h : f.IsReversible) :
    let c := (f.comp f).comp f
    Eq (c.comp c) unit :=
  F4.rec (motive := fun a => ∀ b, IsReversible ⟨a, b⟩ →
    let g := mk a b
    let c := (g.comp g).comp g
    Eq (c.comp c) unit)
    (fun _ n => False.elim (n rfl))
    (F4.rec (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    (F4.rec (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    (F4.rec (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    f.mult f.shift h

end AxisMap

namespace Word

/-- The reversible factor acts trivially on the pinned axes. -/
def reversiblePart (P : Word) : Word := ofAxes fun i => (P.axis i).reversiblePart

/-- The idempotent factor keeps exactly the axes of nonzero multiplier. -/
def idempotentPart (P : Word) : Word := ofAxes fun i => (P.axis i).idempotentPart

/-- A single pair of factors works for both left and right factorization. -/
theorem factorization (P : Word) :
    And P.reversiblePart.IsReversible
      (And P.idempotentPart.Idempotent
        (And (Eq P (P.reversiblePart.comp P.idempotentPart))
          (Eq P (P.idempotentPart.comp P.reversiblePart)))) :=
  have h (i : Axis) := (P.axis i).factorization
  ⟨Axis.rec (h .first).left (h .second).left (h .third).left,
    ext (Axis.rec (h .first).right.left (h .second).right.left (h .third).right.left),
    ext (Axis.rec (h .first).right.right.left (h .second).right.right.left
      (h .third).right.right.left),
    ext (Axis.rec (h .first).right.right.right (h .second).right.right.right
      (h .third).right.right.right)⟩

/-- The square of the cube of every reversible word is the identity. -/
theorem comp_six_of_reversible {P : Word} (h : P.IsReversible) :
    let C := (P.comp P).comp P
    Eq (C.comp C) unit :=
  ext (Axis.rec (AxisMap.comp_six_of_reversible (h .first))
    (AxisMap.comp_six_of_reversible (h .second)) (AxisMap.comp_six_of_reversible (h .third)))

private theorem reversible_or_not (P : Word) : Or P.IsReversible (Not P.IsReversible) :=
  have step (i : Axis) : Or (P.axis i).IsReversible (Not P.IsReversible) :=
    (Bool.eq_false_or_eq_true (F4.beq (P.axis i).mult .zero)).elim
      (fun e => Or.inr (fun h => h i ((F4.beq_eq_true_iff _ _).mp e)))
      (fun e => Or.inl (fun k => Bool.ne_false_of_eq_true ((F4.beq_eq_true_iff _ _).mpr k) e))
  (step .first).elim (fun a => (step .second).elim (fun b =>
    (step .third).elim (fun c => Or.inl (Axis.rec a b c)) Or.inr) Or.inr) Or.inr

/-- The complement of the reversible words in the full monoid. -/
theorem hasCount_nonreversible : HasCount Eq (fun P => Not (IsReversible P)) 2368 :=
  let ⟨j, k, yes, no, sum⟩ := HasCount.split eqEquivalence hasCard
    (fun _ _ e => Eq.subst (motive := IsReversible) e) (fun P _ => reversible_or_not P)
  have a : Eq j 1728 := HasCount.unique eqEquivalence
    (yes.congr (fun _ => ⟨And.right, fun h => ⟨True.intro, h⟩⟩)) hasCount_reversible
  have b : Eq k 2368 := Nat.add_left_cancel
    ((congrArg (fun n => Nat.add n k) a.symm).trans sum)
  Eq.subst (motive := HasCount Eq (fun P => Not (IsReversible P))) b
    (no.congr (fun _ => ⟨And.right, fun h => ⟨True.intro, h⟩⟩))

/-- There are five choices per idempotent axis and twelve per reversible axis. -/
theorem factorCounts :
    And (HasCount Eq Idempotent 125) (And (HasCount Eq IsReversible 1728)
      (And (HasCount Eq (fun P => Not (IsReversible P)) 2368) (Eq (Nat.add 1728 2368) 4096))) :=
  ⟨hasCount_idempotent, hasCount_reversible, hasCount_nonreversible, rfl⟩

end Word
end Omega.ClosedWord
