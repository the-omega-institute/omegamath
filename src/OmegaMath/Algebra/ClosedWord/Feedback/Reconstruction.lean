/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.Feedback.Depth
public import OmegaMath.Algebra.ClosedWord.Feedback.Symmetry

/-!
Omega original.

Reconstruction from graph feedback. The carrier can use any representation
of subsets with extensional membership. Only the incidence axioms refer to
the operation. All round trips and comparisons of operations are pointwise.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord.Feedback

variable {v : Nat} {X : Type} {f : X → X → X} {z : X}
  {a : Edge v → X} {m : X → Edge v → Bool} {r : Nat → Bool}

/-- A representation of all edge subsets with empty graph and singleton graphs. -/
structure Graphs (z : X) (a : Edge v → X) (m : X → Edge v → Bool)
    (pack : (Edge v → Bool) → X) : Prop where
  ext : ∀ x y, (∀ e, Eq (m x e) (m y e)) → Eq x y
  allBits : ∀ w e, Eq (m (pack w) e) (w e)
  empty : ∀ e, Eq (m z e) .false
  single : ∀ e t, Eq (m (a e) t) (Nat.beq (incidence e t) 2)

/-- Encode a graph by the two membership bits of each opposite pair. -/
def encode (m : X → Edge 4 → Bool) (x : X) : Point :=
  let d := fun i => digit (m x (edge4 i .false)) (m x (edge4 i .true))
  ⟨d .first, d .second, d .third⟩

/-- The code retains every membership bit. -/
theorem encodeBit (m : X → Edge 4 → Bool) (x : X) (e : Edge 4) :
    Eq (member (encode m x) e) (m x e) :=
  have rd (a b u : Bool) : Eq (readBit (digit a b) u) (Bool.rec (motive := fun _ => Bool) a b u) :=
    Bool.rec (Bool.rec (Bool.rec rfl rfl u) (Bool.rec rfl rfl u) b)
      (Bool.rec (Bool.rec rfl rfl u) (Bool.rec rfl rfl u) b) a
  have step (i : Axis) (b : Bool) : Eq (readBit ((encode m x).get i) b) (m x (edge4 i b)) :=
    Axis.rec (Bool.rec (rd _ _ .false) (rd _ _ .true) b)
      (Bool.rec (rd _ _ .false) (rd _ _ .true) b) (Bool.rec (rd _ _ .false) (rd _ _ .true) b) i
  (step (index4 e).fst (index4 e).snd).trans (congrArg (m x) (edgeIndex e))

/-- A change of coordinates from a graph carrier to a labelled law. -/
structure Model (f : X → X → X) (z : X) (code : X → Point) (back : Point → X)
    (d : Point) : Prop where
  left : ∀ x, Eq (back (code x)) x
  right : ∀ x, Eq (code (back x)) x
  zero : Eq (code z) .zero
  valid : Valid d
  product : ∀ x y, Eq (code (f x y)) (law d (code x) (code y))
  agreement : ∀ i b k x, Eq (compare (fun y w => code (f (back y) (back w))) i b k x)
    ((gate d i b k).act x)
  shallow : ∀ P, Iff (Generated d 1 P) (Generated d 2 P)
  size : FiniteCount.HasCount Eq (Generated d 1) (shallowSize d)
  full : ∀ P, Generated d 3 P
  count : FiniteCount.HasCount Eq (Generated d 3) 4096

private theorem fourModel {a : Edge 4 → X} {m : X → Edge 4 → Bool}
    {pack : (Edge 4 → Bool) → X} (g : Graphs z a m pack) (h : Axioms 4 X f z a m r) :
    Exists fun d => Model f z (encode m) (fun x => pack (member x)) d :=
  let code := encode m
  let back := fun x => pack (member x)
  have left (x) : Eq (back (code x)) x :=
    g.ext _ _ (fun e => (g.allBits _ _).trans (encodeBit m x e))
  have right (x) : Eq (code (back x)) x :=
    memberExt _ _ (fun _ => (encodeBit _ _ _).trans (g.allBits _ _))
  have bz : Eq (back .zero) z :=
    g.ext _ _ (fun e =>
      have t (b : Bool) : Eq (readBit .zero b) .false := Bool.rec rfl rfl b
      (g.allBits _ _).trans ((congrArg (fun x => readBit x (index4 e).snd)
        (zeroCoord (index4 e).fst)).trans ((t _).trans (g.empty e).symm)))
  have ez : Eq (code z) .zero := (congrArg code bz.symm).trans (right _)
  have ba (e) : Eq (back (atom e)) (a e) :=
    g.ext _ _ (fun _ => (g.allBits _ _).trans ((singletonBit _ _).trans (g.single _ _).symm))
  have inj {x y} (e : Eq (code x) (code y)) : Eq x y :=
    (left _).symm.trans ((congrArg back e).trans (left _))
  let F : Law := fun x y => code (f (back x) (back y))
  have map {x y : Point} {u w : X} (p : Eq (back x) u) (q : Eq (back y) w) :
      Eq (F x y) (code (f u w)) := congrArg code (Eq.map₂ f p q)
  have transfer {x y : Point} (e : Edge 4) (p : Eq (m (back x) e) (m (back y) e)) :
      Eq (member x e) (member y e) :=
    (g.allBits _ _).symm.trans (p.trans (g.allBits _ _))
  have t : Tests F :=
    ⟨fun x y w => (map (left _) rfl).trans
      ((congrArg code (h.assoc (back x) (back y) (back w))).trans (map rfl (left _)).symm),
      fun _ => (map bz rfl).trans ((congrArg code (h.left _)).trans ez),
      fun _ => (map rfl bz).trans ((congrArg code (h.right _)).trans ez),
      fun u x y p i b n =>
        have b' := (congrArg back (edgeAt i b).symm).trans (ba _)
        have k := h.detect (back u) (back x) (back y) (inj p) (edge4 i b)
          (fun q => n ((map rfl b').trans ((congrArg code q).trans ez)))
        (readAt x i b).symm.trans ((transfer _ k).trans (readAt y i b)),
      fun u x y p i b n =>
        have b' := (congrArg back (edgeAt i b).symm).trans (ba _)
        have k := h.detect' (back u) (back x) (back y) (inj p) (edge4 i b)
          (fun q => n ((map b' rfl).trans ((congrArg code q).trans ez)))
        (readAt x i b).symm.trans ((transfer _ k).trans (readAt y i b)),
      fun i b c p =>
        have u := (congrArg back (edgeAt i b).symm).trans (ba _)
        have w := (congrArg back (edgeAt i c).symm).trans (ba _)
        h.live _ _ ((h.pairs i i b c).mpr rfl) (inj ((map u w).symm.trans (p.trans ez.symm))),
      fun i j n b c =>
        have no : Eq (r (incidence (edge4 i b) (edge4 j c))) .false :=
          (Bool.eq_false_or_eq_true _).elim
            (fun p => False.elim (n ((h.pairs _ _ _ _).mp p))) (fun p => p)
        have u := (congrArg back (edgeAt i b).symm).trans (ba _)
        have w := (congrArg back (edgeAt j c).symm).trans (ba _)
        (map u w).trans ((congrArg code (h.silent _ _ no)).trans ez)⟩
  let ⟨n, eq⟩ := t.classify
  ⟨F .one .one, left, right, ez, n, fun x y =>
    (map (left x) (left y)).symm.trans (eq _ _), agreementWord eq,
    equalDepth n, depthCount n, full n, fullCount n⟩

/-- From the three graph axioms alone, recover the four vertices, the
labelled product, the comparison gates and both closure counts. -/
theorem graphReconstruction {pack : (Edge v → Bool) → X}
    (g : Graphs z a m pack) (h : Axioms v X f z a m r) :
    And (Eq v 4) (Exists fun code => Exists fun back => Exists fun d => Model f z code back d) :=
  let R := Exists fun code => Exists fun back => Exists fun d => Model f z code back d
  let T := fun n => ∀ (u : Edge n → X) (w : X → Edge n → Bool) (p : (Edge n → Bool) → X),
    Graphs z u w p → Axioms n X f z u w r → R
  have step : T 4 := fun _ w p g h => ⟨encode w, fun x => p (member x), fourModel g h⟩
  ⟨h.rigidity.left, Eq.subst (motive := T) h.rigidity.left.symm step a m pack g h⟩

end Omega.ClosedWord.Feedback
