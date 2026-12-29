/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.Feedback.Pairs

/-!
Omega original.

Centered words realize every target and commute. An incidence-preserving
relabelling permutes the three opposite pairs and may reverse the sides
within a pair. The latter acts by field conjugation.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord.Feedback

/-- Fixing zero eliminates the translation. -/
theorem centered (P : Word) (h : Eq (P.act .zero) .zero) (x : Point) :
    Eq (P.act x) (P.mult.mul x) :=
  (congrArg (P.mult.mul x).add (P.act_zero.symm.trans h)).trans
    (Point.ext (Axis.rec (F4.add_zero _) (F4.add_zero _) (F4.add_zero _)))

/-- Reach any target from one while fixing zero. -/
theorem reach (z : Point) : Exists fun P : Word =>
    And (Eq (P.act .zero) .zero) (Eq (P.act .one) z) :=
  let P := Word.mk z .zero
  ⟨P, P.act_zero, (centered P P.act_zero _).trans
    (Point.ext (Axis.rec (F4.mul_one _) (F4.mul_one _) (F4.mul_one _)))⟩

/-- Centered words commute. -/
theorem commute (P Q : Word) (h : Eq (P.act .zero) .zero) (k : Eq (Q.act .zero) .zero) :
    Eq (P.comp Q) (Q.comp P) :=
  have p := P.act_zero.symm.trans h
  have q := Q.act_zero.symm.trans k
  have z (a b : Point) (e : Eq b .zero) : Eq (a.mul b) .zero :=
    (congrArg a.mul e).trans
      (Point.ext (Axis.rec (F4.mul_zero _) (F4.mul_zero _) (F4.mul_zero _)))
  Eq.map₂ Word.mk (Point.ext (Axis.rec (F4.mul_comm _ _) (F4.mul_comm _ _) (F4.mul_comm _ _)))
    ((Eq.map₂ Point.add (z P.mult Q.shift q) p).trans
      (Eq.map₂ Point.add (z Q.mult P.shift p) q).symm)

/-- The field involution exchanges the singleton bits. -/
def orient (b : Bool) (x : F4) : F4 := Bool.rec x x.inv b

/-- Reversal respects the field operations. -/
theorem affine (b : Bool) (a x c : F4) :
    Eq (orient b ((a.mul x).add c)) (((orient b a).mul (orient b x)).add (orient b c)) :=
  Bool.rec rfl (F4.eq_of_all₃ (f := fun u v w => ((u.mul v).add w).inv)
    (g := fun u v w => (u.inv.mul v.inv).add w.inv) rfl a x c) b

/-- A disjoint edge is the other side of the same pair. -/
theorem opposite (e t : Edge 4) (h : Eq (incidence e t) 0) :
    Eq (index4 t) ⟨(index4 e).fst, (index4 e).snd.not⟩ :=
  let i := (index4 e).fst
  let j := (index4 t).fst
  let b := (index4 e).snd
  let c := (index4 t).snd
  have p := (Eq.map₂ incidence (edgeIndex e) (edgeIndex t)).trans h
  have q : Eq i j := (axisSplit i j).elim (fun x => x)
    (fun n => False.elim (Nat.zero_ne_one (p.symm.trans (adjacent n b c))))
  have u := (congrArg (fun k => incidence (edge4 i b) (edge4 k c)) q).trans p
  have flip (x y : Bool) : Eq (Bool.rec (motive := fun _ => Nat) 2 0 (x.xor y)) 0 →
      Eq y x.not :=
    Bool.rec (Bool.rec (fun h => False.elim (Nat.succ_ne_zero _ h)) (fun _ => rfl) y)
      (Bool.rec (fun _ => rfl) (fun h => False.elim (Nat.succ_ne_zero _ h)) y) x
  Eq.map₂ Prod.mk q.symm (flip b c ((within i b c).symm.trans u))

/-- Relabel one coordinate. -/
def component (g : Edge 4 → Edge 4) (x : Point) (i : Axis) :=
  let t := index4 (g (edge4 i .false))
  orient t.snd (x.get t.fst)

/-- Pull back pair coordinates. -/
def pull (g : Edge 4 → Edge 4) (x : Point) : Point :=
  ⟨component g x .first, component g x .second, component g x .third⟩

private theorem pullGet (g x i) : Eq ((pull g x).get i) (component g x i) :=
  Axis.rec rfl rfl rfl i

/-- Incidence preservation. -/
def Preserves (g : Edge 4 → Edge 4) :=
  ∀ e t, Eq (incidence (g e) (g t)) (incidence e t)

/-- The coordinate formula pulls back every membership bit. -/
theorem relabel (g : Edge 4 → Edge 4) (keep : Preserves g) (x : Point) (e : Edge 4) :
    Eq (member (pull g x) e) (member x (g e)) :=
  have step (i : Axis) (b : Bool) :
      Eq (readBit (component g x i) b) (member x (g (edge4 i b))) :=
    let t := index4 (g (edge4 i .false))
    have p := opposite (g (edge4 i .false)) (g (edge4 i .true))
      ((keep _ _).trans (within _ _ _))
    have u (a : F4) (v : Bool) : Eq (readBit (orient v a) .false) (readBit a v) :=
      F4.rec (Bool.rec rfl rfl v) (Bool.rec rfl rfl v)
        (Bool.rec rfl rfl v) (Bool.rec rfl rfl v) a
    have w (a : F4) (v : Bool) : Eq (readBit (orient v a) .true) (readBit a v.not) :=
      F4.rec (Bool.rec rfl rfl v) (Bool.rec rfl rfl v)
        (Bool.rec rfl rfl v) (Bool.rec rfl rfl v) a
    Bool.rec (u (x.get t.fst) t.snd) ((w (x.get t.fst) t.snd).trans
      (congrArg (fun z : Prod Axis Bool => readBit (x.get z.fst) z.snd) p.symm)) b
  (congrArg (fun t => readBit t (index4 e).snd) (pullGet g x (index4 e).fst)).trans
    ((step _ _).trans (congrArg (fun u => member x (g u)) (edgeIndex e)))

/-- Pullback intertwines a word with the pullbacks of both coefficients. -/
theorem intertwine (g : Edge 4 → Edge 4) (P : Word) (x : Point) :
    Eq (pull g (P.act x)) ((Word.mk (pull g P.mult) (pull g P.shift)).act (pull g x)) :=
  have step (i : Axis) : Eq (component g (P.act x) i)
      (((component g P.mult i).mul (component g x i)).add (component g P.shift i)) :=
    let t := index4 (g (edge4 i .false))
    (congrArg (orient t.snd) (P.get_act x t.fst)).trans (affine _ _ _ _)
  Point.ext (Axis.rec (step .first) (step .second) (step .third))

/-- Closure under conjugation by incidence-preserving relabellings. -/
theorem conjugate (g k : Edge 4 → Edge 4) (hg : Preserves g) (hk : Preserves k)
    (inv : ∀ e, Eq (k (g e)) e) (P : Word) :
    Exists fun Q : Word => ∀ x, Eq (pull g (P.act (pull k x))) (Q.act x) :=
  let Q := Word.mk (pull g P.mult) (pull g P.shift)
  ⟨Q, fun x =>
    have undo : Eq (pull g (pull k x)) x :=
      memberExt _ _ (fun e => (relabel g hg _ _).trans
        ((relabel k hk _ _).trans (congrArg (member x) (inv e))))
    (intertwine _ _ _).trans (congrArg Q.act undo)⟩

end Omega.ClosedWord.Feedback
