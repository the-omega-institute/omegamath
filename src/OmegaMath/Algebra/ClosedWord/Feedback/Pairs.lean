/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.Feedback.Vertices
public import OmegaMath.Algebra.ClosedWord.Feedback.Tables

/-!
Omega original.

The six edges in opposite pairs. The two membership bits of each pair
give an explicit representation of graphs by field vectors. Incidence
determines the live pairs in both directions.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord.Feedback

/-- The three pairs 01/23, 02/13, 03/12. -/
def edge4 (i : Axis) (b : Bool) : Edge 4 :=
  Axis.rec
    (Bool.rec ⟨0, 1, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
      ⟨2, 3, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ b)
    (Bool.rec ⟨0, 2, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
      ⟨1, 3, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ b)
    (Bool.rec ⟨0, 3, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
      ⟨1, 2, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ b) i

/-- Index an edge by its pair and its side. -/
def index4 (e : Edge 4) : Prod Axis Bool :=
  Bool.rec (motive := fun _ => Prod Axis Bool)
    ⟨Bool.rec (motive := fun _ => Axis)
      (Bool.rec .third .second (Nat.beq e.hi 3)) .first (Nat.beq e.lo 2), .true⟩
    ⟨Bool.rec (motive := fun _ => Axis)
      (Bool.rec .third .second (Nat.beq e.hi 2)) .first (Nat.beq e.hi 1), .false⟩
    (Nat.beq e.lo 0)

/-- Recover both coordinates. -/
theorem indexEdge (i : Axis) (b : Bool) : Eq (index4 (edge4 i b)) ⟨i, b⟩ :=
  Axis.rec (Bool.rec rfl rfl b) (Bool.rec rfl rfl b) (Bool.rec rfl rfl b) i

private theorem below {n : Nat} {P : ∀ i, Nat.lt i n.succ → Prop}
    (last : P n (Nat.le_refl _)) (rest : ∀ i, ∀ h : Nat.lt i n, P i (Nat.le.step h))
    (i : Nat) (h : Nat.lt i n.succ) : P i h :=
  (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h)).elim
    (fun e => Eq.subst (motive := fun j => ∀ t, P j t) e.symm (fun _ => last) h) (rest i)

private theorem none {P : ∀ i, Nat.lt i 0 → Prop} (i : Nat) (h : Nat.lt i 0) : P i h :=
  False.elim (Nat.not_succ_le_zero _ h)

/-- Exhaustion of the six ordered endpoint pairs. -/
theorem edgeIndex (e : Edge 4) : Eq (edge4 (index4 e).fst (index4 e).snd) e :=
  let p := fun (j : Nat) => ∀ (k : Nat.lt j 4) (i : Nat) (l : Nat.lt i j),
    let t := Edge.mk i j l k
    Eq (edge4 (index4 t).fst (index4 t).snd) t
  have step : ∀ j, Nat.lt j 4 → p j :=
    below (fun _ => below rfl
      (below rfl (below rfl none)))
      (below (fun _ => below rfl (below rfl none))
        (below (fun _ => below rfl none) (below (fun _ => none) none)))
  step e.hi e.bound e.bound e.lo e.lt

/-- Edge membership in field coordinates. -/
def member (x : Point) (e : Edge 4) := readBit (x.get (index4 e).fst) (index4 e).snd

/-- Singleton in field coordinates. -/
def atom (e : Edge 4) := edge (index4 e).fst (index4 e).snd

/-- Membership at a specified bit. -/
theorem readAt (x i b) : Eq (member x (edge4 i b)) (readBit (x.get i) b) :=
  congrArg (fun t : Prod Axis Bool => readBit (x.get t.fst) t.snd) (indexEdge i b)

/-- Singleton at a specified bit. -/
theorem edgeAt (i b) : Eq (atom (edge4 i b)) (edge i b) :=
  congrArg (fun t : Prod Axis Bool => edge t.fst t.snd) (indexEdge i b)

/-- Membership determines a graph. -/
theorem memberExt (x y : Point) (p : ∀ e, Eq (member x e) (member y e)) : Eq x y :=
  Point.ext (fun i => bits _ _ (fun b =>
    (readAt x i b).symm.trans ((p _).trans (readAt y i b))))

/-- The diagonal, the opposite edge and the four adjacent edges have
intersection sizes two, zero and one respectively. -/
theorem pairIncidence (i j : Axis) (b c : Bool) :
    And (Eq (member (edge i b) (edge4 j c)) (Nat.beq (incidence (edge4 i b) (edge4 j c)) 2))
      (Eq (incidence (edge4 i b) (edge4 j c))
        (Bool.rec (motive := fun _ => Nat) 1 (Bool.rec (motive := fun _ => Nat) 2 0 (b.xor c))
          (((isolated i .one).get j).beq .one))) :=
  Axis.rec
    (Axis.rec
      (Bool.rec (Bool.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ c) (Bool.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ c) b)
      (Bool.rec (Bool.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ c) (Bool.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ c) b)
      (Bool.rec (Bool.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ c) (Bool.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ c) b) j)
    (Axis.rec
      (Bool.rec (Bool.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ c) (Bool.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ c) b)
      (Bool.rec (Bool.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ c) (Bool.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ c) b)
      (Bool.rec (Bool.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ c) (Bool.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ c) b) j)
    (Axis.rec
      (Bool.rec (Bool.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ c) (Bool.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ c) b)
      (Bool.rec (Bool.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ c) (Bool.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ c) b)
      (Bool.rec (Bool.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ c) (Bool.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ c) b) j) i

/-- A singleton is present exactly at incidence two. -/
theorem singletonBit (e t : Edge 4) : Eq (member (atom e) t) (Nat.beq (incidence e t) 2) :=
  (congrArg (member (atom e)) (edgeIndex t).symm).trans
    ((pairIncidence (index4 e).fst (index4 t).fst (index4 e).snd (index4 t).snd).left.trans
      (congrArg (fun k => Nat.beq k 2) (Eq.map₂ incidence (edgeIndex e) (edgeIndex t))))

/-- Different pairs meet in one vertex. -/
theorem adjacent {i j : Axis} (n : Not (Eq i j)) (b c : Bool) :
    Eq (incidence (edge4 i b) (edge4 j c)) 1 :=
  (pairIncidence i j b c).right.trans (congrArg
    (Bool.rec (motive := fun _ => Nat) 1 (Bool.rec (motive := fun _ => Nat) 2 0 (b.xor c)))
      (congrArg (fun t : F4 => t.beq .one) (away i j n .one)))

/-- Two sides of a pair are equal or disjoint. -/
theorem within (i : Axis) (b c : Bool) :
    Eq (incidence (edge4 i b) (edge4 i c)) (Bool.rec (motive := fun _ => Nat) 2 0 (b.xor c)) :=
  (pairIncidence i i b c).right.trans (congrArg
    (Bool.rec (motive := fun _ => Nat) 1 (Bool.rec (motive := fun _ => Nat) 2 0 (b.xor c)))
      (congrArg (fun t : F4 => t.beq .one) (coord i .one)))

variable {X : Type} {f : X → X → X} {z : X} {a : Edge 4 → X}
  {m : X → Edge 4 → Bool} {r : Nat → Bool}

/-- The live relation is exactly equality of opposite-pair indices. -/
theorem Axioms.pairs (h : Axioms 4 X f z a m r) (i j : Axis) (b c : Bool) :
    Iff (Live r (edge4 i b) (edge4 j c)) (Eq i j) :=
  have self : Eq (r 2) .true := h.reflexive (edge4 .first .false)
  have same : Live r (edge4 i b) (edge4 i c) :=
    (congrArg r (within i b c)).trans (Bool.rec (motive := fun t =>
      Eq (r (Bool.rec (motive := fun _ => Nat) 2 0 t)) .true) self h.rigidity.right.left (b.xor c))
  ⟨fun p => (axisSplit i j).elim (fun t => t) (fun n => False.elim
    (Bool.false_ne_true (h.rigidity.right.right.symm.trans
      ((congrArg r (adjacent n b c)).symm.trans p)))),
    fun e => Eq.subst (motive := fun j => Live r (edge4 i b) (edge4 j c)) e same⟩

/-- Translate the incidence axioms to the block tests. -/
theorem tests {F : Law} (h : Axioms 4 Point F .zero atom member r) : Tests F :=
  ⟨h.assoc, h.left, h.right,
    fun u x y p i b n => (readAt x i b).symm.trans
      ((h.detect u x y p (edge4 i b)
        (fun e => n ((congrArg (F u) (edgeAt i b).symm).trans e))).trans (readAt y i b)),
    fun u x y p i b n => (readAt x i b).symm.trans
      ((h.detect' u x y p (edge4 i b)
        (fun e => n ((congrArg (fun v => F v u) (edgeAt i b).symm).trans e))).trans (readAt y i b)),
    fun i b c e => h.live _ _ ((h.pairs i i b c).mpr rfl)
      ((Eq.map₂ F (edgeAt _ _) (edgeAt _ _)).trans e),
    fun i j n b c =>
      have s := (Bool.eq_false_or_eq_true (r (incidence (edge4 i b) (edge4 j c)))).elim
        (fun p => False.elim (n ((h.pairs _ _ _ _).mp p))) (fun p => p)
      (Eq.map₂ F (edgeAt i b).symm (edgeAt j c).symm).trans (h.silent _ _ s)⟩

/-- Incidence response of the classified operations. -/
def respond (k : Nat) : Bool := (Nat.beq k 1).not

private theorem block (e t : Edge 4) : Iff (Live respond e t) (Eq (index4 e).fst (index4 t).fst) :=
  let i := (index4 e).fst
  let j := (index4 t).fst
  let b := (index4 e).snd
  let c := (index4 t).snd
  have p := Eq.map₂ incidence (edgeIndex e).symm (edgeIndex t).symm
  have on (a : Axis) : Live respond (edge4 a b) (edge4 a c) :=
    (congrArg respond (within a b c)).trans (Bool.rec (motive := fun t =>
      Eq (respond (Bool.rec (motive := fun _ => Nat) 2 0 t)) .true) rfl rfl (b.xor c))
  ⟨fun h => (axisSplit i j).elim (fun q => q) (fun n => False.elim
    (Bool.false_ne_true ((congrArg respond (p.trans (adjacent n b c))).symm.trans h))),
    fun q => (congrArg respond p).trans (Eq.subst
      (motive := fun k => Live respond (edge4 i b) (edge4 k c)) q (on i))⟩

private theorem nonempty (x : Point) (n : Not (Eq x .zero)) :
    Exists fun e => Not (Eq (member x e) (member .zero e)) :=
  have split (a : F4) : Or (Eq a .zero)
      (Exists fun b => Not (Eq (readBit a b) (readBit .zero b))) :=
    F4.rec (.inl rfl) (.inr ⟨.true, fun e => Bool.false_ne_true e.symm⟩)
      (.inr ⟨.false, fun e => Bool.false_ne_true e.symm⟩)
      (.inr ⟨.true, fun e => Bool.false_ne_true e.symm⟩) a
  have pick (i : Axis) (p : Exists fun b => Not (Eq (readBit (x.get i) b) (readBit .zero b))) :
      Exists fun e => Not (Eq (member x e) (member .zero e)) :=
    let ⟨b, q⟩ := p
    ⟨edge4 i b, fun h => q ((readAt x i b).symm.trans (h.trans
      ((readAt .zero i b).trans (congrArg (fun t => readBit t b) (zeroCoord i)))))⟩
  (split x.first).elim (fun a => (split x.second).elim (fun b =>
    (split x.third).elim (fun c => False.elim (n (Point.ext (Axis.rec a b c))))
      (pick .third)) (pick .second)) (pick .first)

/-- Every classified table realizes all the original incidence tests. -/
theorem Tests.axioms {F : Law} (h : Tests F) : Axioms 4 Point F .zero atom member respond :=
  ⟨h.assoc, h.left, h.right, nonempty, fun u x y e _ => h.detect u x y e _ _,
    fun u x y e _ => h.detect' u x y e _ _,
    fun e t p => Eq.subst (motive := fun j =>
      Not (Eq (F (atom e) (edge j (index4 t).snd)) .zero)) ((block e t).mp p)
      (h.live (index4 e).fst (index4 e).snd (index4 t).snd),
    fun e t p => h.silent _ _
      (fun u => Bool.false_ne_true (p.symm.trans ((block e t).mpr u))) _ _,
    ⟨⟨edge4 .first .false, edge4 .first .true,
        fun e => Nat.ne_of_lt (Nat.le.step (Nat.le_refl 1)) (congrArg Edge.lo e), rfl⟩,
      ⟨edge4 .first .false, edge4 .second .false,
        fun e => Nat.ne_of_lt (Nat.le_refl 2) (congrArg Edge.hi e), rfl⟩⟩⟩

/-- Exact count under the original axioms, allowing any response function. -/
theorem labelledCount :
    FiniteCount.HasCount (fun f g : Law => ∀ x y, Eq (f x y) (g x y))
      (fun F => Exists fun r => Axioms 4 Point F .zero atom member r) 27 :=
  count27.congr (fun _ => ⟨fun h => ⟨respond, h.axioms⟩, fun p =>
    let ⟨_, h⟩ := p
    tests h⟩)

end Omega.ClosedWord.Feedback
