/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.ClockOrbit
public import OmegaMath.Algebra.ClosedWord.Difference

/-!
Omega original.

Integer functions on the clock orbits. Restriction to selected coordinates gives
a linear parametrization, expressed by existence and pointwise uniqueness so that
no function extensionality is needed. A discrete primitive reconstructs differences
without dividing by three.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord.Word

open FiniteCount

variable {P : Word} {x : Point}

/-- The specified values may be assigned arbitrarily and determine a unique function.
The number of free integer coordinates is the rank of the subgroup. -/
def FreeCoordinates (V : (Point → Int) → Prop) (S : Point → Prop) (n : Nat) : Prop :=
  And (HasCount Eq S n)
    (And (∀ a : Point → Int, Exists fun g : Point → Int =>
      And (V g) (∀ x, S x → Eq (g x) (a x)))
      (∀ g k, V g → V k → (∀ x, S x → Eq (g x) (k x)) → ∀ x, Eq (g x) (k x)))

/-- Evaluate a function according to position relative to the orbit representative. -/
def byPosition (P : Word) (start next prev : Point → Int) (x : Point) : Int :=
  Bool.rec (motive := fun _ => Int)
    (Bool.rec (motive := fun _ => Int) (prev x) (next x) (P.firstOnOrbit (P.inv.act x)))
    (start x) (P.firstOnOrbit x)

private theorem positions (h : P.IsClock) (s : P.CycleStart x) (a b c : Point → Int) :
    And (Eq (P.byPosition a b c x) (a x))
      (And (Eq (P.byPosition a b c (P.act x)) (b (P.act x)))
        (Eq (P.byPosition a b c (P.inv.act x)) (c (P.inv.act x)))) :=
  have no {y : Point} (e : Not (P.Representative y)) : Eq (P.firstOnOrbit y) .false :=
    (Bool.eq_false_or_eq_true _).elim (fun t => False.elim (e t)) (fun t => t)
  have ne := s.neighbours h
  have change (y : Point) (u v : Bool) (hu : Eq (P.firstOnOrbit y) u)
      (hv : Eq (P.firstOnOrbit (P.inv.act y)) v) :
      Eq (P.byPosition a b c y) (Bool.rec (motive := fun _ => Int)
        (Bool.rec (motive := fun _ => Int) (c y) (b y) v) (a y) u) :=
    Eq.map₂ (fun i j => Bool.rec (motive := fun _ => Int)
      (Bool.rec (motive := fun _ => Int) (c y) (b y) j) (a y) i) hu hv
  ⟨change x .true _ s.left rfl,
    change _ .false .true (no ne.left)
      ((congrArg P.firstOnOrbit (act_inv h.reversible x)).trans s.left),
    change _ .false .false (no ne.right)
      ((congrArg P.firstOnOrbit (inv_act_sq h x)).trans (no ne.left))⟩

/-- Restricting invariant functions to the orbit representatives gives 22 free values. -/
theorem invariant_coordinates (h : P.IsClock) : FreeCoordinates P.Invariant P.Representative 22 :=
  ⟨hasCount_representatives h,
    fun a =>
      let g := P.byPosition a (P.Uinv a) (P.U a)
      have const (r : Point) (s : P.CycleStart r) :
          And (Eq (g (P.act r)) (g r)) (Eq (g (P.inv.act r)) (g r)) :=
        have e := positions h s a (P.Uinv a) (P.U a)
        ⟨e.right.left.trans ((congrArg a (act_inv h.reversible r)).trans e.left.symm),
          e.right.right.trans ((congrArg a (inv_act h.reversible r)).trans e.left.symm)⟩
      ⟨g, orbit_induction h (S := fun x => Eq (g (P.act x)) (g x))
        (congrArg g (act_clockCenter h)) (fun r s =>
          have e := const r s
          ⟨e.left, (congrArg g (act_sq h r)).trans (e.right.trans e.left.symm),
            (congrArg g (inv_act h.reversible r)).trans e.right.symm⟩),
        fun x p => congrArg (fun t => Bool.rec (motive := fun _ => Int)
          (Bool.rec (motive := fun _ => Int) (P.U a x) (P.Uinv a x)
            (P.firstOnOrbit (P.inv.act x))) (a x) t) p⟩,
    fun g k hg hk e => orbit_induction h (S := fun x => Eq (g x) (k x))
      (e _ (representative_center h)) (fun r s =>
        have same := e r s.left
        ⟨same, (hg r).trans (same.trans (hk r).symm),
          (hg.inv_act h r).trans (same.trans (hk.inv_act h r).symm)⟩)⟩

/-- Start at zero and integrate two specified differences backwards around the triple. -/
def primitive (P : Word) (a : Point → Int) : Point → Int :=
  P.byPosition (fun _ => Int.zero) (fun x => ((a (P.act x)).neg.sub (a x)))
    (fun x => (a x).neg)

private theorem cancel {a b c : Int} (e : Eq (a.add c) (b.add c)) : Eq a b :=
  Int.add_left_cancel ((Int.add_comm c a).trans (e.trans (Int.add_comm b c)))

private theorem primitive_values (h : P.IsClock) (a : Point → Int) (x : Point)
    (ne : Not (P.Representative x)) : Eq (P.Dplus (P.primitive a) x) (a x) :=
  let g := P.primitive a
  orbit_induction h (S := fun x => Not (P.Representative x) → Eq (P.Dplus g x) (a x))
    (fun e => False.elim (e (representative_center h))) (fun r s =>
      have p := positions h s (fun _ => Int.zero) (fun x => (a (P.act x)).neg.sub (a x))
        (fun x => (a x).neg)
      have sub (b c : Int) : Eq (b.sub (b.sub c)) c :=
        cancel ((Int.sub_add_cancel b (b.sub c)).trans
          ((Int.sub_add_cancel b c).symm.trans (Int.add_comm _ _)))
      ⟨fun e => False.elim (e s.left),
        fun _ => (Eq.map₂ Int.sub ((congrArg g (act_sq h r)).trans p.right.right)
          (p.right.left.trans (congrArg (fun z => (a z).neg.sub (a (P.act r)))
            (act_sq h r)))).trans (sub _ _),
        fun _ => (Eq.map₂ Int.sub ((congrArg g (inv_act h.reversible r)).trans p.left)
          p.right.right).trans ((Int.zero_sub _).trans (Int.neg_neg _))⟩) x ne

/-- Restricting to the two other positions of every triple gives 42 free values. -/
theorem difference_coordinates (h : P.IsClock) :
    FreeCoordinates P.ZeroOrbitSum (fun x => Not (P.Representative x)) 42 :=
  ⟨hasCount_nonrepresentatives h, fun a => ⟨P.Dplus (P.primitive a),
    zeroOrbitSum_of_inImage_Dplus h ⟨P.primitive a, fun _ => rfl⟩, primitive_values h a⟩,
    fun g k hg hk e => orbit_induction h (S := fun x => Eq (g x) (k x))
      ((hg.center h).trans (hk.center h).symm) (fun r s =>
        have next := e _ (s.neighbours h).left
        have prev := e _ (s.neighbours h).right
        have total : Eq (P.sumOrbit g r) (P.sumOrbit k r) := (hg r).trans (hk r).symm
        ⟨cancel (cancel (total.trans
          (Eq.map₂ Int.add (congrArg (k r).add next.symm) prev.symm))), next, prev⟩)⟩

/-- Every zero-sum integer function is a forward difference, with an explicit primitive. -/
theorem inImage_Dplus_iff (h : P.IsClock) (f : Point → Int) :
    Iff (InImage P.Dplus f) (P.ZeroOrbitSum f) :=
  Iff.intro (zeroOrbitSum_of_inImage_Dplus h) (fun hf =>
    ⟨P.primitive f, (difference_coordinates h).right.right _ _
      (zeroOrbitSum_of_inImage_Dplus h ⟨P.primitive f, fun _ => rfl⟩) hf (primitive_values h f)⟩)

/-- The same 42 coordinates describe the image in either direction and the skew image. -/
theorem difference_images (h : P.IsClock) (f : Point → Int) :
    And (Iff (InImage P.Dminus f) (P.ZeroOrbitSum f))
      (Iff (InImage P.contrast f) (P.ZeroOrbitSum f)) :=
  ⟨(inImage_Dminus_iff h.reversible f).trans (inImage_Dplus_iff h f),
    (inImage_contrast_iff h f).trans (inImage_Dplus_iff h f)⟩

end Omega.ClosedWord.Word
