/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.Feedback.Gates

/-!
Omega original.

Generation by agreement gates. Reversible products supply all translations
and rotations. A local reset is available at depth one or first appears
at depth three, according to the coefficient on that axis.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord.Feedback

variable {d : Point} {k : Nat} {P : Word}

/-- A reversible product has an inverse in the same closure. -/
theorem Generated.undo (g : Generated d k P) (h : P.IsReversible) :
    Exists fun Q => And (Generated d k Q) (Eq (P.comp Q) .unit) :=
  let A := P.comp P
  let B := A.comp P
  have e : Eq (P.comp (P.comp (P.comp B))) .unit :=
    (Word.comp_assoc P P _).symm.trans
      ((Word.comp_assoc A P B).symm.trans (Word.comp_six_of_reversible h))
  ⟨P.comp (P.comp B), g.comp (g.comp ((g.comp g).comp g)), e⟩

/-- The commutator supplies a single bit toggle. -/
theorem toggle (h : Valid d) (i : Axis) (b : Bool) : Generated d 1 (shift (edge i b)) :=
  let ⟨_, _, f, g, R, S, e⟩ := commutator h i b
  let ⟨Q, q, inv⟩ := (g.comp f).undo (S.comp R)
  let t := shift (edge i b)
  have p := (congrArg (fun z : Word => z.comp Q) e).trans
    ((Word.comp_assoc _ _ _).trans ((congrArg t.comp inv).trans (Word.comp_unit _)))
  Eq.subst (motive := Generated d 1) p ((f.comp g).comp q)

private theorem shiftSingle (h : Valid d) (i : Axis) (a : F4) :
    Generated d 1 (shift (isolated i a)) :=
  have e : Eq ((shift (edge i .false)).comp (shift (edge i .true))) (shift (isolated i .one)) :=
    Axis.rec rfl rfl rfl i
  F4.rec (Eq.subst (motive := fun x => Generated d 1 (shift x)) (empty i).symm unit)
    (Eq.subst (motive := Generated d 1) e ((toggle h i .false).comp (toggle h i .true)))
    (toggle h i .false) (toggle h i .true) a

/-- All translations are present at depth one. -/
theorem translations (h : Valid d) (x : Point) : Generated d 1 (shift x) :=
  have e : Eq ((shift (isolated .first x.first)).comp
      ((shift (isolated .second x.second)).comp (shift (isolated .third x.third)))) (shift x) :=
    Word.ext (Axis.rec rfl (AxisMap.ext rfl (F4.add_zero x.second))
      (AxisMap.ext rfl ((F4.add_zero (x.third.add .zero)).trans (F4.add_zero x.third))))
  Eq.subst (motive := Generated d 1) e
    ((shiftSingle h _ _).comp ((shiftSingle h _ _).comp (shiftSingle h _ _)))

/-- Both rotations on every axis come from a single available turn. -/
theorem nonzeroScale (h : Valid d) (i : Axis) (a : F4) (ha : Not (Eq a .zero)) :
    Generated d 1 (scale i a) :=
  let ⟨b, g⟩ := turnAvailable h i
  have lin := (translations h .one).comp g
  have form : Eq ((shift .one).comp (turn i b)) (scale i (bit b.not)) :=
    Axis.rec (Bool.rec rfl rfl b) (Bool.rec rfl rfl b) (Bool.rec rfl rfl b) i
  have square : Eq (((shift .one).comp (turn i b)).comp ((shift .one).comp (turn i b)))
      (scale i (bit b)) :=
    Axis.rec (Bool.rec rfl rfl b) (Bool.rec rfl rfl b) (Bool.rec rfl rfl b) i
  have both (c : Bool) : Generated d 1 (scale i (bit c.not)) →
      Generated d 1 (scale i (bit c)) →
      And (Generated d 1 (scale i .two)) (Generated d 1 (scale i .three)) :=
    Bool.rec (fun x y => ⟨y, x⟩) (fun x y => ⟨x, y⟩) c
  let ⟨u, v⟩ := both b (Eq.subst (motive := Generated d 1) form lin)
    (Eq.subst (motive := Generated d 1) square (lin.comp lin))
  have one : Generated d 1 (scale i .one) := Axis.rec unit unit unit i
  F4.rec (motive := fun a => Not (Eq a .zero) → Generated d 1 (scale i a))
    (fun p => False.elim (p rfl)) (fun _ => one) (fun _ => u) (fun _ => v) a ha

/-- Reset an axis at the first permitted depth. -/
theorem reset (h : Valid d) (hk : Nat.le 1 k) (i : Axis)
    (ok : Eq (d.get i) .one → Nat.le 3 k) : Generated d k (scale i .zero) :=
  have choose (a : F4) : Not (Eq a .zero) → (Eq a .one → Nat.le 3 k) →
      Exists fun b => Exists fun r => And (Nat.lt r k) (Eq (power (a.mul (bit b)) r) .one) :=
    F4.rec (fun p => False.elim (p rfl)) (fun _ t => ⟨.false, 2, t rfl, rfl⟩)
      (fun _ _ => ⟨.true, 0, hk, rfl⟩) (fun _ _ => ⟨.false, 0, hk, rfl⟩) a
  let ⟨b, r, v, e⟩ := choose _ (h i) ok
  have cancel : Eq ((shift .one).comp ((shift .one).comp (scale i .zero))) (scale i .zero) :=
    Axis.rec rfl rfl rfl i
  have p : Eq ((shift .one).comp (gate d i b r)) (scale i .zero) :=
    (congrArg (fun t => (shift .one).comp
      ((shift .one).comp (scale i (F4.one.add t)))) e).trans cancel
  Eq.subst (motive := Generated d k) p
    (((translations h .one).mono hk).comp (generator i b r v))

/-- Assemble three independent dilations and the final translation. -/
theorem synthesize (h : Valid d) (hk : Nat.le 1 k) (P : Word)
    (ok : ∀ i, Eq (d.get i) .one → Eq (P.mult.get i) .zero → Nat.le 3 k) :
    Generated d k P :=
  have axis (i : Axis) : Generated d k (scale i (P.mult.get i)) :=
    match F4.decEq (P.mult.get i) .zero with
    | .isTrue e => Eq.subst (motive := fun t => Generated d k (scale i t)) e.symm
        (reset h hk i (fun u => ok i u e))
    | .isFalse n => (nonzeroScale h i _ n).mono hk
  have reconstruct (a b : F4) :
      Eq ((AxisMap.mk .one b).comp ((AxisMap.mk a .zero).comp .unit)) ⟨a, b⟩ :=
    congrArg (AxisMap.mk .one b).comp (AxisMap.comp_unit _)
  have e : Eq ((shift P.shift).comp ((scale .first P.mult.first).comp
      ((scale .second P.mult.second).comp (scale .third P.mult.third)))) P :=
    Word.ext (Axis.rec (reconstruct _ _)
      ((congrArg (AxisMap.mk .one P.shift.second).comp (AxisMap.unit_comp _)).trans
        (reconstruct _ _))
      (congrArg (AxisMap.mk .one P.shift.third).comp
        ((AxisMap.unit_comp _).trans (AxisMap.unit_comp ⟨P.mult.third, .zero⟩))))
  Eq.subst (motive := Generated d k) e (((translations h P.shift).mono hk).comp
    ((axis .first).comp ((axis .second).comp (axis .third))))

/-- Depth three generates every word. -/
theorem full (h : Valid d) (P : Word) : Generated d 3 P :=
  synthesize h (Nat.le.step (Nat.le.step (Nat.le_refl 1))) P (fun _ _ _ => Nat.le_refl 3)

/-- No reset at a coefficient equal to one. -/
def Eligible (d : Point) (P : Word) : Prop :=
  ∀ i, Eq (d.get i) .one → (P.axis i).IsReversible

private theorem small (b : Bool) (r : Nat) (h : Nat.lt r 2) :
    Not (Eq (F4.one.add (power (bit b) r)) .zero) :=
  have t (k : Nat) : Nat.lt k 2 → Eq ((F4.one.add (power (bit b) k)).beq .zero) .false :=
    Nat.casesOn k (fun _ => Bool.rec rfl rfl b) (fun j e =>
      have z : Eq j 0 := Nat.le_antisymm
        (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ e)) (Nat.zero_le _)
      Eq.subst (motive := fun j => Eq ((F4.one.add (power (bit b) j.succ)).beq .zero) .false)
        z.symm (Bool.rec rfl rfl b))
  fun e => Bool.false_ne_true ((t r h).symm.trans ((F4.beq_eq_true_iff _ _).mpr e))

private theorem permitted (i : Axis) (b : Bool) (r : Nat) (hr : Nat.lt r 2) :
    Eligible d (gate d i b r) :=
  fun j hd =>
    let a := F4.one.add (power ((d.get i).mul (bit b)) r)
    let u := power ((d.get i).mul (bit b)) r
    have rev : ((scale i a).axis j).IsReversible :=
      have val (t : F4) : Eq ((scale i (F4.one.add t)).axis j).mult
          (F4.one.add ((isolated i t).get j)) :=
        Axis.rec (Axis.rec rfl rfl rfl j) (Axis.rec rfl rfl rfl j)
          (Axis.rec rfl rfl rfl j) i
      fun e => (axisSplit i j).elim
        (fun p =>
          have coeff := (congrArg d.get p).trans hd
          have v := (congrArg (isolated i (power ((d.get i).mul (bit b)) r)).get p.symm).trans
            ((coord _ _).trans (congrArg (fun t : F4 => power (t.mul (bit b)) r) coeff))
          small b r hr ((congrArg F4.one.add v).symm.trans ((val u).symm.trans e)))
        (fun n => F4.zero_ne_one (e.symm.trans ((val u).trans
          (congrArg F4.one.add (away i j n _)))))
    have s : ((shift .one).axis j).IsReversible :=
      fun e => F4.zero_ne_one (e.symm.trans (Point.get_const .one j))
    Eq.subst (motive := AxisMap.IsReversible) (Word.axis_comp _ _ j).symm (s.comp rev)

/-- Every product of depth at most two respects the reset obstruction. -/
theorem depthTwoNonzero (g : Generated d 2 P) : Eligible d P :=
  g (Eligible d) (fun i _ => Word.reversible_unit i) permitted
    (fun A B a b i e => Eq.subst (motive := AxisMap.IsReversible)
      (Word.axis_comp A B i).symm ((a i e).comp (b i e)))

/-- The obstruction is sufficient already at depth one. -/
theorem shallow (h : Valid d) (P : Word) : Iff (Generated d 1 P) (Eligible d P) :=
  ⟨fun g => depthTwoNonzero (g.mono (Nat.le.step (Nat.le_refl 1))),
    fun p => synthesize h (Nat.le_refl 1) P (fun i e q => False.elim (p i e q))⟩

/-- Depth two adds no words. -/
theorem equalDepth (h : Valid d) (P : Word) : Iff (Generated d 1 P) (Generated d 2 P) :=
  ⟨fun g => g.mono (Nat.le.step (Nat.le_refl 1)),
    fun g => (shallow h P).mpr (depthTwoNonzero g)⟩

/-- Depth three is necessary in general. -/
theorem sharp : Not (Generated .one 2 (.constant .zero)) :=
  fun g => depthTwoNonzero g .first rfl rfl

open FiniteCount

/-- One unrestricted slope for each singleton coefficient, in addition
to the three nonzero choices. -/
def extra (a : F4) : Nat := Bool.rec 1 0 (a.beq .one)

/-- Number of singleton coefficients. -/
def singletons (d : Point) :=
  ((extra d.first).add (extra d.second)).add (extra d.third)

/-- The size of either shallow closure. -/
def shallowSize (d : Point) :=
  Nat.mul 64 ((Nat.pow 4 (singletons d)).mul (Nat.pow 3 (Nat.sub 3 (singletons d))))

private def allowed (a x : F4) := Eq a .one → Not (Eq x .zero)

private theorem slopes (a : F4) : HasCount Eq (allowed a) (Nat.add 3 (extra a)) :=
  have free (t : F4) (e : Eq (t.beq .one) .false) : HasCount Eq (allowed t) 4 :=
    F4.hasCard.congr (fun _ => ⟨fun _ p => False.elim
      (Bool.false_ne_true (e.symm.trans ((F4.beq_eq_true_iff _ _).mpr p))), fun _ => True.intro⟩)
  F4.rec (free .zero rfl)
    (AxisMap.hasCount_nonzero.congr (fun _ => ⟨fun n _ => n, fun h => h rfl⟩))
    (free .two rfl) (free .three rfl) a

private theorem productSize (d : Point) :
    Eq (Nat.mul 64 ((Nat.add 3 (extra d.first)).mul
      ((Nat.add 3 (extra d.second)).mul (Nat.add 3 (extra d.third))))) (shallowSize d) :=
  have step (a b c : Bool) :
      let f := Bool.rec (motive := fun _ => Nat) 1 0
      let n := ((f a).add (f b)).add (f c)
      Eq ((Nat.add 3 (f a)).mul ((Nat.add 3 (f b)).mul (Nat.add 3 (f c))))
        ((Nat.pow 4 n).mul (Nat.pow 3 (Nat.sub 3 n))) :=
    Bool.rec (Bool.rec (Bool.rec rfl rfl c) (Bool.rec rfl rfl c) b)
      (Bool.rec (Bool.rec rfl rfl c) (Bool.rec rfl rfl c) b) a
  congrArg (Nat.mul 64) (step (d.first.beq .one) (d.second.beq .one) (d.third.beq .one))

/-- Independent slope choices and 64 translations count the shallow closure. -/
theorem depthCount (h : Valid d) : HasCount Eq (Generated d 1) (shallowSize d) :=
  let p := HasCount.prod eqEquivalence eqEquivalence (slopes d.second) (slopes d.third)
    (fun _ _ e => Eq.subst (motive := allowed d.second) e)
  let q := HasCount.prod eqEquivalence (bothEquivalence eqEquivalence eqEquivalence)
    (slopes d.first) p (fun _ _ e => Eq.subst (motive := allowed d.first) e)
  let t := HasCount.prod eqEquivalence
    (bothEquivalence eqEquivalence (bothEquivalence eqEquivalence eqEquivalence))
    Point.hasCard q (fun _ _ _ _ => True.intro)
  Eq.subst (motive := HasCount Eq (Generated d 1)) (productSize d)
    (HasCount.image eqEquivalence t
      (fun u => Word.mk ⟨u.snd.fst, u.snd.snd.fst, u.snd.snd.snd⟩ u.fst)
      (fun _ v => (shallow h _).mpr (Axis.rec v.right.left v.right.right.left v.right.right.right))
      (fun _ _ _ _ e => Eq.map₂ Word.mk
        (Point.ext (Axis.rec e.right.left e.right.right.left e.right.right.right)) e.left)
      (fun _ _ _ _ e =>
        have u := congrArg Word.mult e
        ⟨congrArg Word.shift e, congrArg Point.first u, congrArg Point.second u,
          congrArg Point.third u⟩)
      (fun P g =>
        let u := (shallow h P).mp g
        ⟨⟨P.shift, P.mult.first, P.mult.second, P.mult.third⟩,
          ⟨True.intro, u .first, u .second, u .third⟩, rfl⟩))

/-- The minimum shallow size is attained at the full graph. -/
theorem sharpCount : HasCount Eq (Generated .one 1) 1728 :=
  depthCount (d := .one) (fun i e => F4.zero_ne_one (e.symm.trans (Point.get_const .one i)))

/-- The unrestricted depth-three closure has exactly 4096 words. -/
theorem fullCount (h : Valid d) : HasCount Eq (Generated d 3) 4096 :=
  Word.hasCard.congr (fun P => ⟨fun _ => full h P, fun _ => True.intro⟩)

end Omega.ClosedWord.Feedback
