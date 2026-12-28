/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.Coordinates

/-!
Omega original.

An affine clock is determined up to reversal by its orbit partition, its invariant
integer functions or its integer difference image. The centre and a point differing
from it in every coordinate suffice to recover the orientation up to a global reversal.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord.Word

open FiniteCount

/-- For a clock, the orbit of a point consists of the point and its two neighbours. -/
def OnOrbit (P : Word) (x y : Point) : Prop :=
  Or (Eq y x) (Or (Eq y (P.act x)) (Eq y (P.inv.act x)))

/-- Equality of orbit partitions, expressed as equality of membership tests. -/
def SameOrbits (P Q : Word) : Prop :=
  ∀ x y, Iff (P.OnOrbit x y) (Q.OnOrbit x y)

/-- Equality of the spaces of invariant integer functions. -/
def SameFixedSpace (P Q : Word) : Prop :=
  ∀ f : Point → Int, Iff (P.Invariant f) (Q.Invariant f)

/-- Equality of the images of the forward differences. -/
def SameDifferenceSpace (P Q : Word) : Prop :=
  ∀ f : Point → Int, Iff (InImage P.Dplus f) (InImage Q.Dplus f)

variable {P Q : Word}

/-- A clock remains a clock when reversed. -/
theorem IsClock.inv (h : P.IsClock) : P.inv.IsClock :=
  fun i => Eq.subst (motive := AxisMap.IsClock) (axis_inv P i).symm
    ((h i).elim (fun e => Or.inr (congrArg F4.inv e)) (fun e => Or.inl (congrArg F4.inv e)))

/-- Two reversals restore the word. -/
theorem inv_inv (h : P.IsReversible) : Eq P.inv.inv P :=
  (eq_iff_act _ _).mpr fun x =>
    (congrArg P.inv.inv.act (act_inv h x).symm).trans (act_inv h.inv (P.act x))

/-- Reversal exchanges the two neighbours of every point. -/
theorem sameOrbits_inv (h : P.IsClock) : SameOrbits P.inv P :=
  fun x _ =>
    have e := (eq_iff_act _ _).mp (inv_inv h.reversible) x
    ⟨Or.rec Or.inl (Or.rec (fun a => Or.inr (Or.inr a))
      (fun a => Or.inr (Or.inl (a.trans e)))),
      Or.rec Or.inl (Or.rec (fun a => Or.inr (Or.inr (a.trans e.symm)))
        (fun a => Or.inr (Or.inl a)))⟩

/-- Translating the two test points by a common vector still separates words. -/
theorem eq_of_act_add_one {x : Point} (a : Eq (P.act x) (Q.act x))
    (b : Eq (P.act (Point.one.add x)) (Q.act (Point.one.add x))) : Eq P Q :=
  let T : Word := ⟨.one, x⟩
  have same : Eq (P.comp T) (Q.comp T) :=
    (eq_iff_act_zero_one _ _).mpr
      ⟨(act_comp P T .zero).trans (a.trans (act_comp Q T .zero).symm),
        (act_comp P T .one).trans (b.trans (act_comp Q T .one).symm)⟩
  have twice : Eq (T.comp T) unit :=
    congrArg (mk .one) (Point.ext (Axis.rec (F4.add_self x.first)
      (F4.add_self x.second) (F4.add_self x.third)))
  have undo (R : Word) : Eq ((R.comp T).comp T) R :=
    (comp_assoc _ _ _).trans ((congrArg R.comp twice).trans (comp_unit R))
  (undo P).symm.trans ((congrArg (fun R => comp R T) same).trans (undo Q))

private theorem not_unit (h : P.IsClock) : Not (Eq P unit) :=
  fun e =>
    have high : Eq P.mult.first.high .true :=
      (h .first).elim (fun q => congrArg F4.high q) (fun q => congrArg F4.high q)
    Bool.ne_false_of_eq_true high (congrArg (fun T => T.mult.first.high) e)

/-- Even one-sided preservation of the orbits forces a single orientation on all axes. -/
theorem recover_of_onOrbit (h : P.IsClock) (k : Q.IsClock)
    (step : ∀ x, Q.OnOrbit x (P.act x)) : Or (Eq P Q) (Eq P (Q.comp Q)) :=
  let c := Q.clockCenter
  have f := act_clockCenter k
  have g : Eq (Q.inv.act c) c :=
    (congrArg Q.inv.act f).symm.trans (act_inv k.reversible c)
  have fix : Eq (P.act c) c :=
    (step c).elim (fun e => e) (Or.rec (fun e => e.trans f) (fun e => e.trans g))
  (step (Point.one.add c)).elim
    (fun e => False.elim (not_unit h (eq_of_act_add_one
      (fix.trans (act_unit c).symm) (e.trans (act_unit _).symm))))
    (Or.rec (fun e => Or.inl (eq_of_act_add_one (fix.trans f.symm) e))
      (fun e => Or.inr ((eq_of_act_add_one (fix.trans g.symm) e).trans
        (comp_self_of_clock k).symm)))

/-- A clock is determined by its orbit partition up to inversion. -/
theorem sameOrbits_iff (h : P.IsClock) (k : Q.IsClock) :
    Iff (SameOrbits P Q) (Or (Eq P Q) (Eq P (Q.comp Q))) :=
  ⟨fun s => recover_of_onOrbit h k (fun x => (s x _).mp (Or.inr (Or.inl rfl))),
    Or.rec (fun e => Eq.subst (motive := fun T => SameOrbits T Q) e.symm
      (fun _ _ => Iff.rfl))
      (fun e => Eq.subst (motive := fun T => SameOrbits T Q)
        (e.trans (comp_self_of_clock k)).symm (sameOrbits_inv k))⟩

private def hit (y x : Point) : Nat :=
  Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq y.code x.code)

private def indicator (y x : Point) : Int := Int.ofNat (hit y x)

private theorem hit_or_zero (x y : Point) :
    Or (Eq y x) (Eq (indicator y x) Int.zero) :=
  (Bool.eq_false_or_eq_true (Nat.beq y.code x.code)).elim
    (fun e => Or.inl ((Point.code_eq_iff y x).mp (Nat.eq_of_beq_eq_true e)))
    (fun e => Or.inr (Eq.subst (motive := fun b =>
      Eq (indicator y x) (Int.ofNat (Bool.rec (motive := fun _ => Nat) 0 1 b))) e rfl))

private theorem nonzero (y a b : Point) :
    Not (Eq (((indicator y y).add (indicator y a)).add (indicator y b)) Int.zero) :=
  fun e =>
    have one : Eq (hit y y) 1 :=
      congrArg (fun t => Bool.rec (motive := fun _ => Nat) 0 1 t) (Nat.beq_refl y.code)
    have total : Eq (Nat.add (Nat.add (hit y y) (hit y a)) (hit y b)) 0 :=
      Int.ofNat_inj.mp e
    Nat.succ_ne_zero 0 (one.symm.trans
      (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero total).left).left)

private theorem detect (Q : Word) (x y : Point)
    (test : And (Eq (indicator y x) Int.zero)
      (And (Eq (indicator y (Q.act x)) Int.zero) (Eq (indicator y (Q.inv.act x)) Int.zero)) →
      False) : Q.OnOrbit x y :=
  (hit_or_zero x y).elim Or.inl (fun a =>
    (hit_or_zero (Q.act x) y).elim (fun e => Or.inr (Or.inl e)) (fun b =>
      (hit_or_zero (Q.inv.act x) y).elim (fun e => Or.inr (Or.inr e))
        (fun c => False.elim (test ⟨a, b, c⟩))))

/-- A clock and its reverse have the same invariant functions. -/
theorem sameFixedSpace_inv (h : P.IsClock) : SameFixedSpace P.inv P :=
  fun f => ⟨fun a x => (a (P.act x)).symm.trans (congrArg f (act_inv h.reversible x)),
    fun a => a.inv_act h⟩

/-- The invariant functions recover a clock up to reversal, by testing point indicators
summed over each orbit. -/
theorem sameFixedSpace_iff (h : P.IsClock) (k : Q.IsClock) :
    Iff (SameFixedSpace P Q) (Or (Eq P Q) (Eq P (Q.comp Q))) :=
  ⟨fun s => recover_of_onOrbit h k (fun x =>
    let y := P.act x
    detect Q x y (fun e =>
      have inv := (s _).mpr (invariant_sumOrbit k (indicator y))
      nonzero y (Q.act y) (Q.inv.act y) ((inv x).trans
        (Eq.map₂ Int.add (Eq.map₂ Int.add e.left e.right.left) e.right.right)))),
    Or.rec (fun e => Eq.subst (motive := fun T => SameFixedSpace T Q) e.symm
      (fun _ => Iff.rfl))
      (fun e => Eq.subst (motive := fun T => SameFixedSpace T Q)
        (e.trans (comp_self_of_clock k)).symm (sameFixedSpace_inv k))⟩

/-- Forward differences in either orientation have the same image. -/
theorem sameDifferenceSpace_inv (h : P.IsClock) : SameDifferenceSpace P.inv P :=
  fun f => inImage_Dminus_iff h.reversible f

/-- The image of the forward difference recovers the clock up to reversal.
A step leaving an orbit gives a point indicator whose difference has nonzero orbit sum. -/
theorem sameDifferenceSpace_iff (h : P.IsClock) (k : Q.IsClock) :
    Iff (SameDifferenceSpace P Q) (Or (Eq P Q) (Eq P (Q.comp Q))) :=
  ⟨fun s => recover_of_onOrbit h k (fun x =>
    let y := P.act x
    detect Q x y (fun e =>
      let d := P.Dplus (indicator y)
      have z := zeroOrbitSum_of_inImage_Dplus k ((s d).mp ⟨indicator y, fun _ => rfl⟩)
      have atZero (t : Point) (a : Eq (indicator y t) Int.zero) :
          Eq (d t) (indicator y (P.act t)) :=
        (congrArg (indicator y (P.act t)).sub a).trans (Int.sub_zero _)
      nonzero y (P.act (Q.act x)) (P.act (Q.inv.act x))
        ((Eq.map₂ Int.add (Eq.map₂ Int.add (atZero x e.left) (atZero _ e.right.left))
          (atZero _ e.right.right)).symm.trans (z x)))),
    Or.rec (fun e => Eq.subst (motive := fun T => SameDifferenceSpace T Q) e.symm
      (fun _ => Iff.rfl))
      (fun e => Eq.subst (motive := fun T => SameDifferenceSpace T Q)
        (e.trans (comp_self_of_clock k)).symm (sameDifferenceSpace_inv k))⟩

/-- Equality of the zero-orbit-sum subgroups detects exactly the same inverse pair. -/
theorem sameZeroOrbitSum_iff (h : P.IsClock) (k : Q.IsClock) :
    Iff (∀ f, Iff (P.ZeroOrbitSum f) (Q.ZeroOrbitSum f)) (Or (Eq P Q) (Eq P (Q.comp Q))) :=
  Iff.trans (Iff.intro
    (fun s f => (inImage_Dplus_iff h f).trans ((s f).trans (inImage_Dplus_iff k f).symm))
    (fun s f => (inImage_Dplus_iff h f).symm.trans ((s f).trans (inImage_Dplus_iff k f))))
    (sameDifferenceSpace_iff h k)

/-- The low bit of the first multiplier selects one orientation of each clock. -/
def Positive (P : Word) : Prop := Eq P.mult.first.low .true

/-- Inversion changes the selected orientation. -/
theorem positive_inv_iff (h : P.IsClock) : Iff P.inv.Positive (Not P.Positive) :=
  have e : Eq P.inv.mult.first.low P.mult.first.low.not :=
    (h .first).elim
      (fun q => (congrArg (fun t => F4.low (F4.inv t)) q).trans
        (congrArg (fun t => Bool.not (F4.low t)) q).symm)
      (fun q => (congrArg (fun t => F4.low (F4.inv t)) q).trans
        (congrArg (fun t => Bool.not (F4.low t)) q).symm)
  ⟨fun a b => Bool.ne_false_of_eq_true a (e.trans (congrArg Bool.not b)),
    fun n => (Bool.eq_false_or_eq_true P.mult.first.low).elim (fun a => False.elim (n a))
      (fun b => e.trans (congrArg Bool.not b))⟩

/-- A clock differs from its inverse. -/
theorem ne_inv (h : P.IsClock) : Not (Eq P P.inv) :=
  fun e =>
    have n : Not P.Positive :=
      fun a => (positive_inv_iff h).mp (Eq.subst (motive := Positive) e a) a
    n (Eq.subst (motive := Positive) e.symm ((positive_inv_iff h).mpr n))

/-- Exactly 256 clocks have the selected orientation. Inversion bijects them with
the remaining clocks. -/
theorem hasCount_positive : HasCount Eq (fun P => And (IsClock P) P.Positive) 256 :=
  let ⟨j, k, left, right, total⟩ := HasCount.split eqEquivalence hasCount_clock
    (fun _ _ e => Eq.subst (motive := Positive) e) (fun P _ =>
      (Bool.eq_false_or_eq_true P.mult.first.low).elim Or.inl (fun e =>
        Or.inr (fun a => Bool.ne_false_of_eq_true a e)))
  have rev : HasCount Eq (fun P => And (IsClock P) P.Positive) k :=
    HasCount.image eqEquivalence right inv
      (fun _ a => ⟨a.left.inv, (positive_inv_iff a.left).mpr a.right⟩)
      (fun _ _ _ _ => congrArg inv)
      (fun _ _ a b e => (inv_inv a.left.reversible).symm.trans
        ((congrArg inv e).trans (inv_inv b.left.reversible)))
      (fun _ a => ⟨_, ⟨a.left.inv, fun b => (positive_inv_iff a.left).mp b a.right⟩,
        (inv_inv a.left.reversible).symm⟩)
  have size : Eq (Nat.mul 2 j) 512 :=
    (Nat.two_mul j).trans ((congrArg (Nat.add j) (HasCount.unique eqEquivalence left rev)).trans
      total)
  have val : Eq j 256 := Nat.eq_of_mul_eq_mul_left Nat.two_pos size
  Eq.subst (motive := HasCount Eq (fun P => And (IsClock P) P.Positive)) val left

/-- The 512 clocks give 256 unordered inverse pairs, counted by orbit partition. -/
theorem hasCount_inversePairs : HasCount SameOrbits IsClock 256 :=
  have equiv : Equivalence SameOrbits :=
    ⟨fun _ _ _ => Iff.rfl, fun e x y => (e x y).symm,
      fun e g x y => (e x y).trans (g x y)⟩
  HasCount.image equiv hasCount_positive (fun P => P)
    (fun _ a => a.left)
    (fun _ _ _ _ e => Eq.subst (motive := SameOrbits _) e (equiv.refl _))
    (fun _ _ a b s => ((sameOrbits_iff a.left b.left).mp s).elim (fun e => e)
      (fun e => False.elim ((positive_inv_iff b.left).mp
        (Eq.subst (motive := Positive) (e.trans (comp_self_of_clock b.left)) a.right) b.right)))
    (fun P h => (Bool.eq_false_or_eq_true P.mult.first.low).elim
      (fun a => ⟨P, ⟨h, a⟩, equiv.refl _⟩)
      (fun e => ⟨P.inv, ⟨h.inv, (positive_inv_iff h).mpr
        (fun a => Bool.ne_false_of_eq_true a e)⟩, equiv.symm (sameOrbits_inv h)⟩))

end Omega.ClosedWord.Word
