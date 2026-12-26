/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchiveClockRecovery
import all OmegaMath.Computability.ArchiveClockApproximation
import all OmegaMath.Computability.ArchiveClockSearch

/-! Omega original.

The bound `n(n-1)/2` on the length of a shortest ambiguous record is attained for every number
`n ≥ 2` of states by systems with the same five actions and a constant reading.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability
open Omega

/-! ### Three states whose shortest ambiguous record has length three -/

/-- The three states of the example. -/
inductive ArchiveTriple where
  | first
  | second
  | third

/-- `first ↦ x`, `second ↦ y`, `third ↦ z`. -/
def ArchiveTriple.choose {C : Sort u} (x y z : C) (s : ArchiveTriple) : C :=
  ArchiveTriple.rec (motive := fun _ => C) x y z s

/-- The first action sends states 0 and 1 to 0 and 2, the second sends 0 and 2 to 1 and 2, and
    the third keeps states 1 and 2. Other moves are illegal and the reading is constant. -/
def archiveTripleStep (s action : ArchiveTriple) : Option (PProd ArchiveTriple Unit) :=
  let go := fun (t : ArchiveTriple) => Option.some (PProd.mk t Unit.unit)
  action.choose
    (s.choose (go .first) (go .third) Option.none)
    (s.choose (go .second) Option.none (go .third))
    (s.choose Option.none (go .second) (go .third))

/-- Only the third action in state 2 costs one. -/
def archiveTripleCost (s action : ArchiveTriple) : Int :=
  action.choose Int.zero Int.zero (s.choose Int.zero Int.zero Int.one)

/-- Equality test for the three states. -/
def sameArchiveTriple (s t : ArchiveTriple) : Bool :=
  s.choose (t.choose Bool.true Bool.false Bool.false) (t.choose Bool.false Bool.true Bool.false)
    (t.choose Bool.false Bool.false Bool.true)

/-- The three states, and also the three actions, in order. -/
def archiveTripleList : List ArchiveTriple :=
  List.cons .first (List.cons .second (List.cons .third List.nil))

/-- The two allowed starts 0 and 1. -/
def archiveTripleStarts : List ArchiveTriple := List.cons .first (List.cons .second List.nil)

/-- The record of the first, second and third action in turn. -/
def archiveTripleRecord : List (PProd ArchiveTriple Unit) :=
  List.cons ⟨.first, Unit.unit⟩ (List.cons ⟨.second, Unit.unit⟩
    (List.cons ⟨.third, Unit.unit⟩ List.nil))

/-- The test holds exactly for equal states. -/
theorem sameArchiveTriple_iff (s t : ArchiveTriple) : Iff (Eq (sameArchiveTriple s t) Bool.true)
    (Eq s t) :=
  Iff.intro
    (ArchiveTriple.rec (motive := fun s => Eq (sameArchiveTriple s t) Bool.true → Eq s t)
      (ArchiveTriple.rec (motive := fun t => Eq (sameArchiveTriple .first t) Bool.true →
          Eq .first t)
        (fun _ => rfl) (fun h => False.elim (falseDoesNotEqualTrue h))
        (fun h => False.elim (falseDoesNotEqualTrue h)) t)
      (ArchiveTriple.rec (motive := fun t => Eq (sameArchiveTriple .second t) Bool.true →
          Eq .second t)
        (fun h => False.elim (falseDoesNotEqualTrue h)) (fun _ => rfl)
        (fun h => False.elim (falseDoesNotEqualTrue h)) t)
      (ArchiveTriple.rec (motive := fun t => Eq (sameArchiveTriple .third t) Bool.true →
          Eq .third t)
        (fun h => False.elim (falseDoesNotEqualTrue h))
        (fun h => False.elim (falseDoesNotEqualTrue h)) (fun _ => rfl) t) s)
    (fun h => Eq.subst (motive := fun t => Eq (sameArchiveTriple s t) Bool.true) h
      (ArchiveTriple.rec (motive := fun s => Eq (sameArchiveTriple s s) Bool.true) rfl rfl rfl s))

/-- The list contains all three states. -/
theorem archiveTripleList_complete (s : ArchiveTriple) :
    Exists (fun i => Eq (archiveStartAt archiveTripleList i) (Option.some s)) :=
  ArchiveTriple.rec (motive := fun s =>
      Exists (fun i => Eq (archiveStartAt archiveTripleList i) (Option.some s)))
    (Exists.intro Nat.zero rfl) (Exists.intro Nat.zero.succ rfl)
    (Exists.intro Nat.zero.succ.succ rfl) s

/-- The constant reading passes its own equality test. -/
theorem archiveUnitReading_iff (x y : Unit) : Iff (Eq Bool.true Bool.true) (Eq x y) :=
  Iff.intro (fun _ => rfl) (fun _ => rfl)

private theorem archiveTripleSearchRun : Eq (searchArchiveClock sameArchiveTriple
    (fun _ _ => Bool.true)
      sameArchiveCost archiveTripleStep archiveTripleCost archiveTripleList archiveTripleStarts
      (archiveStatePairBudget archiveTripleList.length))
    (ArchiveSearchResult.mismatch ⟨Nat.zero, Nat.zero.succ, archiveTripleRecord⟩) := rfl

/-- The search with the pair budget of three states returns the record of all three actions. -/
theorem archiveTripleSearch : Eq (searchArchiveClock sameArchiveTriple
    (fun _ _ => Bool.true) sameArchiveCost
      archiveTripleStep archiveTripleCost archiveTripleList archiveTripleStarts
          (archiveStatePairBudget archiveTripleList.length))
    (ArchiveSearchResult.mismatch ⟨Nat.zero, Nat.zero.succ, archiveTripleRecord⟩) :=
        archiveTripleSearchRun

/-- For the three-state system, the record of all three actions replays from states 0 and 1 with
    costs 0 and 1, and no record of length at most two replays with different costs. -/
theorem archive_triple_shortest_ambiguity :
    And (And (Eq (replayArchiveClock archiveTripleStep archiveTripleCost
        (fun _ _ => Bool.true) archiveTripleRecord
          .first) (Option.some Int.zero))
        (Eq (replayArchiveClock archiveTripleStep archiveTripleCost
            (fun _ _ => Bool.true) archiveTripleRecord
          .second) (Option.some Int.one)))
      (Not (allowedReplayAmbiguityWithin archiveTripleStep archiveTripleCost (fun _ _ => Bool.true)
        (fun x => Exists (fun i => Eq (archiveStartAt archiveTripleStarts i) (Option.some x)))
        Nat.zero.succ.succ)) :=
  And.intro (And.intro rfl rfl)
    (searchArchiveClock_shortest sameArchiveTriple sameArchiveTriple_iff
        (fun _ _ => Bool.true) archiveUnitReading_iff
      sameArchiveCost sameArchiveCost_iff archiveTripleStep archiveTripleCost archiveTripleList
      archiveTripleStarts
      (archiveStatePairBudget archiveTripleList.length) archiveTripleList_complete _
          archiveTripleSearch)

/-! ### Five actions on a line of states -/

/-- A state on a line with `N + 1` places, given by the numbers of places below and above it. -/
structure ArchiveLine (N : Nat) where
  below : Nat
  above : Nat
  total : Eq (below.add above) N

/-- A place is determined by the number of places below it. -/
theorem ArchiveLine.ext {N : Nat} {x y : ArchiveLine N} (same : Eq x.below y.below) : Eq x y :=
  have aboves : Eq x.above y.above := Nat.add_left_cancel
    ((x.total.trans y.total.symm).trans (congrArg (fun b : Nat => b.add y.above) same.symm))
  (Eq.rec (motive := fun b _ => ∀ a (h : Eq (b.add a) N), Eq x.above a → Eq x ⟨b, a, h⟩)
    (fun _ _ hs => Eq.rec
      (motive := fun a _ => ∀ h : Eq (x.below.add a) N, Eq x ⟨x.below, a, h⟩)
      (fun _ => rfl) hs _) same) y.above y.total aboves

/-- The five actions. -/
inductive ArchiveLineAction where
  | up
  | down
  | top
  | bottom
  | compare

/-- The parity of a natural number, `true` for even numbers. -/
def archiveEven (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) Bool.true (fun _ previous => previous.not) n

/-- Select the result of an action by its name. -/
def ArchiveLineAction.choose {C : Sort u} (up down top bottom compare : C)
    (a : ArchiveLineAction) : C :=
  ArchiveLineAction.rec (motive := fun _ => C) up down top bottom compare a

/-- Move one place up, which is illegal at the top. -/
def archiveLineUp {N : Nat} (x : ArchiveLine N) : Option (PProd (ArchiveLine N) Unit) :=
  Nat.rec (motive := fun a => Eq (x.below.add a) N → Option (PProd (ArchiveLine N) Unit))
    (fun _ => Option.none)
    (fun a _ h => Option.some
      ⟨⟨x.below.succ, a, (Nat.succ_add x.below a).trans h⟩, Unit.unit⟩)
    x.above x.total

/-- Move one place down, which is illegal at the bottom. -/
def archiveLineDown {N : Nat} (x : ArchiveLine N) : Option (PProd (ArchiveLine N) Unit) :=
  Nat.rec (motive := fun b => Eq (b.add x.above) N → Option (PProd (ArchiveLine N) Unit))
    (fun _ => Option.none)
    (fun b _ h => Option.some
      ⟨⟨b, x.above.succ, (Nat.succ_add b x.above).symm.trans h⟩, Unit.unit⟩)
    x.below x.total

/-- The given result if the action is legal, and no result otherwise. -/
def archiveLineWhen {N : Nat} (legal : Bool) (result : Option (PProd (ArchiveLine N) Unit)) :
    Option (PProd (ArchiveLine N) Unit) :=
  Bool.rec (motive := fun _ => Option (PProd (ArchiveLine N) Unit)) Option.none result legal

/-- The transitions on a line of `N + 1` places. `up` and `down` move by one place and are illegal
    at the last place. `top` is legal at even distance from the top place, keeps the top place
    and moves other states up. `bottom` is legal at the bottom place, which it keeps, and at odd
    distance from it, where it moves down. `compare` is legal at the two lowest places and keeps
    them. The reading is constant. -/
def archiveLineStep {N : Nat} (x : ArchiveLine N) (action : ArchiveLineAction) :
    Option (PProd (ArchiveLine N) Unit) :=
  action.choose (archiveLineUp x) (archiveLineDown x)
    (Nat.casesOn (motive := fun _ => Option (PProd (ArchiveLine N) Unit)) x.above
      (Option.some ⟨x, Unit.unit⟩) (fun a => archiveLineWhen (archiveEven a.succ)
          (archiveLineUp x)))
    (Nat.casesOn (motive := fun _ => Option (PProd (ArchiveLine N) Unit)) x.below
      (Option.some ⟨x, Unit.unit⟩) (fun b => archiveLineWhen (archiveEven b) (archiveLineDown x)))
    (Nat.casesOn (motive := fun _ => Option (PProd (ArchiveLine N) Unit)) x.below
      (Option.some ⟨x, Unit.unit⟩) (fun b =>
        Nat.casesOn (motive := fun _ => Option (PProd (ArchiveLine N) Unit)) b
          (Option.some ⟨x, Unit.unit⟩) (fun _ => Option.none)))

/-- Only `compare` one place above the bottom costs one. -/
def archiveLineCost {N : Nat} (x : ArchiveLine N) (action : ArchiveLineAction) : Int :=
  action.choose Int.zero Int.zero Int.zero Int.zero
    (Nat.casesOn (motive := fun _ => Int) x.below Int.zero (fun _ => Int.one))

/-- The bottom and the top place are the allowed starts. -/
def archiveLineStarts (N : Nat) : List (ArchiveLine N) :=
  List.cons ⟨Nat.zero, N, Nat.zero_add N⟩ (List.cons ⟨N, Nat.zero, rfl⟩ List.nil)

/-- The depth of the pair of places `p` and `p + d`, with `u` places above the higher one. Pairs
    at greater distance come first. Pairs at even distance are met going up, others going down. -/
private def lineRank (p u d : Nat) : Nat :=
  (archiveStatePairBudget (p.add u).succ).add
    (Bool.rec (motive := fun _ => Nat) u p (archiveEven d))

private def lineCovers {N : Nat} (k : Nat) (x y : ArchiveLine N) : Prop :=
  Exists (fun d : Nat => And (Eq (x.below.add d.succ) y.below)
    (Nat.le (lineRank x.below y.above d.succ) k))

private def lineCovered {N : Nat} (k : Nat) (x y : ArchiveLine N) : Prop :=
  Or (Eq x y) (Or (lineCovers k x y) (lineCovers k y x))

private theorem atSuccess {N : Nat} {x y : ArchiveLine N}
    (h : Eq (Option.some (PProd.mk x Unit.unit)) (Option.some (PProd.mk y Unit.unit))) : Eq x y :=
  congrArg (fun o : Option (PProd (ArchiveLine N) Unit) => (o.getD ⟨x, Unit.unit⟩).fst) h

private theorem notNone {X : Type u} {x : X} {P : Prop}
    (h : Eq (Option.none : Option X) (Option.some x)) : P :=
  False.elim (noReplayAtMissingStart x h)

private theorem rankUp (p u d : Nat) :
    Nat.le (lineRank p.succ u d) (lineRank p u.succ d).succ :=
  have level : Eq (archiveStatePairBudget (p.succ.add u).succ)
      (archiveStatePairBudget (p.add u.succ).succ) :=
    congrArg (fun n : Nat => archiveStatePairBudget n.succ) (Nat.succ_add p u)
  Eq.subst (motive := fun b : Nat => Nat.le
      (b.add (Bool.rec (motive := fun _ => Nat) u p.succ (archiveEven d)))
      (lineRank p u.succ d).succ) level.symm
    (Nat.add_le_add_left (Bool.rec (motive := fun e =>
        Nat.le (Bool.rec (motive := fun _ => Nat) u p.succ e)
          (Bool.rec (motive := fun _ => Nat) u.succ p e).succ)
      (Nat.le.step (Nat.le.step (Nat.le_refl u))) (Nat.le_refl p.succ) (archiveEven d)) _)

private theorem rankDown (p u d : Nat) :
    Nat.le (lineRank p u.succ d) (lineRank p.succ u d).succ :=
  have level : Eq (archiveStatePairBudget (p.succ.add u).succ)
      (archiveStatePairBudget (p.add u.succ).succ) :=
    congrArg (fun n : Nat => archiveStatePairBudget n.succ) (Nat.succ_add p u)
  Eq.subst (motive := fun b : Nat => Nat.le (lineRank p u.succ d)
      (b.add (Bool.rec (motive := fun _ => Nat) u p.succ (archiveEven d))).succ) level.symm
    (Nat.add_le_add_left (Bool.rec (motive := fun e =>
        Nat.le (Bool.rec (motive := fun _ => Nat) u.succ p e)
          (Bool.rec (motive := fun _ => Nat) u p.succ e).succ)
      (Nat.le_refl u.succ) (Nat.le.step (Nat.le.step (Nat.le_refl p))) (archiveEven d)) _)

private theorem notTrue {b : Bool} (h : Eq b.not Bool.true) : Eq b Bool.false :=
  Bool.rec (motive := fun b => Eq b.not Bool.true → Eq b Bool.false) (fun _ => rfl)
    (fun wrong => False.elim (falseDoesNotEqualTrue wrong)) b h

/-- Leaving the last pair at an even distance reaches the next distance one step deeper. -/
private theorem rankTop (p d : Nat) (even : Eq (archiveEven d.succ) Bool.true) :
    Eq (lineRank p.succ Nat.zero d) (lineRank p Nat.zero d.succ).succ :=
  have entry : Eq (lineRank p.succ Nat.zero d) (archiveStatePairBudget p.succ.succ) :=
    congrArg (fun e : Bool => (archiveStatePairBudget p.succ.succ).add
      (Bool.rec (motive := fun _ => Nat) Nat.zero p.succ e)) (notTrue even)
  have leave : Eq (lineRank p Nat.zero d.succ) ((archiveStatePairBudget p.succ).add p) :=
    congrArg (fun e : Bool => (archiveStatePairBudget p.succ).add
      (Bool.rec (motive := fun _ => Nat) Nat.zero p e)) even
  entry.trans ((Nat.add_comm p.succ (archiveStatePairBudget p.succ)).trans
    (congrArg Nat.succ leave.symm))

/-- Leaving the last pair at an odd distance reaches the next distance one step deeper. -/
private theorem rankBottom (u d : Nat) (even : Eq (archiveEven d) Bool.true) :
    Eq (lineRank Nat.zero u.succ d) (lineRank Nat.zero u d.succ).succ :=
  have level (n : Nat) : Eq (archiveStatePairBudget (Nat.zero.add n).succ)
      (archiveStatePairBudget n.succ) :=
    congrArg (fun n : Nat => archiveStatePairBudget n.succ) (Nat.zero_add n)
  have entry : Eq (lineRank Nat.zero u.succ d) (archiveStatePairBudget u.succ.succ) :=
    (congrArg (fun e : Bool => (archiveStatePairBudget (Nat.zero.add u.succ).succ).add
      (Bool.rec (motive := fun _ => Nat) u.succ Nat.zero e)) even).trans (level u.succ)
  have leave : Eq (lineRank Nat.zero u d.succ) ((archiveStatePairBudget u.succ).add u) :=
    (congrArg (fun e : Bool => (archiveStatePairBudget (Nat.zero.add u).succ).add
      (Bool.rec (motive := fun _ => Nat) u Nat.zero e.not)) even).trans
      (congrArg (fun b : Nat => b.add u) (level u))
  entry.trans ((Nat.add_comm u.succ (archiveStatePairBudget u.succ)).trans
    (congrArg Nat.succ leave.symm))

private theorem whenLegal {N : Nat} {legal : Bool} {result : Option (PProd (ArchiveLine N) Unit)}
    {next : PProd (ArchiveLine N) Unit} (h : Eq (archiveLineWhen legal result) (Option.some next)) :
    And (Eq legal Bool.true) (Eq result (Option.some next)) :=
  Bool.rec (motive := fun b => Eq (archiveLineWhen b result) (Option.some next) →
      And (Eq b Bool.true) (Eq result (Option.some next)))
    (fun h => notNone h) (fun h => And.intro rfl h) legal h

private theorem topMoves {N p a : Nat} {h : Eq (p.add a.succ) N}
    {next : PProd (ArchiveLine N) Unit}
    (moved : Eq (archiveLineStep (ArchiveLine.mk p a.succ h) .top) (Option.some next)) :
    And (Eq (archiveEven a.succ) Bool.true)
      (Eq (archiveLineUp (ArchiveLine.mk p a.succ h)) (Option.some next)) :=
  whenLegal moved

private theorem bottomMoves {N b u : Nat} {h : Eq (b.succ.add u) N}
    {next : PProd (ArchiveLine N) Unit}
    (moved : Eq (archiveLineStep (ArchiveLine.mk b.succ u h) .bottom) (Option.some next)) :
    And (Eq (archiveEven b) Bool.true)
      (Eq (archiveLineDown (ArchiveLine.mk b.succ u h)) (Option.some next)) :=
  whenLegal moved

private theorem comparesLowPlaces {N b u : Nat} {h : Eq (b.succ.succ.add u) N}
    {next : PProd (ArchiveLine N) Unit}
    (moved : Eq (archiveLineStep (ArchiveLine.mk b.succ.succ u h) .compare) (Option.some next)) :
    False :=
  notNone moved

/-- What one synchronous step does to a pair of places at positive distance. -/
private def lineEdge {N : Nat} (k : Nat) (x y : ArchiveLine N) (a : ArchiveLineAction) : Prop :=
  ∀ l r, Eq (archiveLineStep x a) (Option.some l) → Eq (archiveLineStep y a) (Option.some r) →
    And (Eq (archiveLineCost x a) (archiveLineCost y a)) (lineCovered k.succ l.fst r.fst)

private theorem coversPlaces {N k p d u : Nat} (above : Nat) (h1 : Eq (p.add above) N)
    (q : Nat) (h2 : Eq (q.add u) N) (gap : Eq (p.add d.succ) q)
    (deep : Nat.le (lineRank p u d.succ) k) :
    lineCovered k (ArchiveLine.mk p above h1) (ArchiveLine.mk q u h2) :=
  Or.inr (Or.inl (Exists.intro d (And.intro gap deep)))

private theorem landing {N k : Nat} {x y : ArchiveLine N} {l r : PProd (ArchiveLine N) Unit}
    (hl : Eq (Option.some (PProd.mk x Unit.unit)) (Option.some l))
    (hr : Eq (Option.some (PProd.mk y Unit.unit)) (Option.some r))
    (covered : lineCovered k x y) : lineCovered k l.fst r.fst :=
  Eq.subst (motive := fun z => lineCovered k z r.fst) (atSuccess hl)
    (Eq.subst (motive := lineCovered k x) (atSuccess hr) covered)

private theorem edgeUp {N k p d : Nat} (u : Nat)
    (h1 : Eq (p.add (u.succ.add d.succ)) N) (h2 : Eq ((p.add d.succ).add u.succ) N)
    (deep : Nat.le (lineRank p u.succ d.succ) k) {l r : PProd (ArchiveLine N) Unit}
    (hl : Eq (archiveLineUp (ArchiveLine.mk p (u.succ.add d.succ) h1)) (Option.some l))
    (hr : Eq (archiveLineUp (ArchiveLine.mk (p.add d.succ) u.succ h2)) (Option.some r)) :
    lineCovered k.succ l.fst r.fst :=
  landing hl hr (coversPlaces (u.succ.add d) _ (p.add d.succ).succ _ (Nat.succ_add p d.succ)
    (Nat.le_trans (rankUp p u d.succ) (Nat.succ_le_succ deep)))

private theorem edgeDown {N k d u : Nat} (p : Nat)
    (h1 : Eq (p.succ.add (u.add d.succ)) N) (h2 : Eq ((p.succ.add d.succ).add u) N)
    (deep : Nat.le (lineRank p.succ u d.succ) k) {l r : PProd (ArchiveLine N) Unit}
    (hl : Eq (archiveLineDown (ArchiveLine.mk p.succ (u.add d.succ) h1)) (Option.some l))
    (hr : Eq (archiveLineDown (ArchiveLine.mk (p.succ.add d.succ) u h2)) (Option.some r)) :
    lineCovered k.succ l.fst r.fst :=
  landing hl hr (coversPlaces (u.add d.succ).succ _ (p.succ.add d) _ (Nat.succ_add p d).symm
    (Nat.le_trans (rankDown p u d.succ) (Nat.succ_le_succ deep)))

private theorem placeEdges {N k p d u : Nat}
    (h1 : Eq (p.add (u.add d.succ)) N) (h2 : Eq ((p.add d.succ).add u) N)
    (deep : Nat.le (lineRank p u d.succ) k)
    (early : Nat.lt k ((archiveStatePairBudget N).add N.pred)) (a : ArchiveLineAction) :
    lineEdge k (ArchiveLine.mk p (u.add d.succ) h1) (ArchiveLine.mk (p.add d.succ) u h2) a :=
  let E := fun (p d u : Nat) (a : ArchiveLineAction) => ∀ (h1 : Eq (p.add (u.add d.succ)) N)
    (h2 : Eq ((p.add d.succ).add u) N), Nat.le (lineRank p u d.succ) k →
    lineEdge k (ArchiveLine.mk p (u.add d.succ) h1) (ArchiveLine.mk (p.add d.succ) u h2) a
  (ArchiveLineAction.rec (motive := fun a => E p d u a)
    (Nat.casesOn (motive := fun u => E p d u .up) u
      (fun _ _ _ _ _ _ hr => notNone hr)
      (fun u h1 h2 deep _ _ hl hr => And.intro rfl (edgeUp u h1 h2 deep hl hr)))
    (Nat.casesOn (motive := fun p => E p d u .down) p
      (fun _ _ _ _ _ hl _ => notNone hl)
      (fun p h1 h2 deep _ _ hl hr => And.intro rfl (edgeDown p h1 h2 deep hl hr)))
    (Nat.casesOn (motive := fun u => E p d u .top) u
      (Nat.casesOn (motive := fun d => E p d Nat.zero .top) d
        (fun _ _ _ _ _ hl hr => And.intro rfl
          (landing (topMoves hl).right hr (Or.inl (ArchiveLine.ext rfl))))
        (fun d _ _ deep _ _ hl hr => And.intro rfl
          (landing (topMoves hl).right hr
            (coversPlaces _ _ (p.add d.succ.succ) _ (Nat.succ_add p d.succ)
              (Nat.le_trans (Nat.le_of_eq (rankTop p d.succ
                (Eq.subst (motive := fun n => Eq (archiveEven n) Bool.true)
                  (Nat.zero_add d.succ.succ) (topMoves hl).left)))
                (Nat.succ_le_succ deep))))))
      (fun u h1 h2 deep _ _ hl hr =>
        And.intro rfl (edgeUp u h1 h2 deep (topMoves hl).right (topMoves hr).right)))
    (Nat.casesOn (motive := fun p => E p d u .bottom) p
      (Nat.casesOn (motive := fun d => E Nat.zero d u .bottom) d
        (fun _ _ _ _ _ hl hr => And.intro rfl
          (landing hl (bottomMoves hr).right (Or.inl (ArchiveLine.ext rfl))))
        (fun d _ _ deep _ _ hl hr => And.intro rfl
          (landing hl (bottomMoves hr).right
            (coversPlaces _ _ (Nat.zero.add d.succ) _ rfl
              (Nat.le_trans (Nat.le_of_eq (rankBottom u d.succ
                (Eq.subst (motive := fun n => Eq (archiveEven n) Bool.true)
                  (Nat.zero_add d.succ) (bottomMoves hr).left)))
                (Nat.succ_le_succ deep))))))
      (fun p h1 h2 deep _ _ hl hr =>
        And.intro rfl (edgeDown p h1 h2 deep (bottomMoves hl).right (bottomMoves hr).right)))
    (Nat.casesOn (motive := fun p => E p d u .compare) p
      (Nat.casesOn (motive := fun d => E Nat.zero d u .compare) d
        (fun _ h2 deep _ _ _ _ =>
          have size : Eq u.succ N := (congrArg Nat.succ (Nat.zero_add u)).symm.trans
            ((Nat.succ_add Nat.zero u).symm.trans h2)
          have last : Eq (lineRank Nat.zero u Nat.zero.succ)
              ((archiveStatePairBudget N).add N.pred) :=
            Eq.subst (motive := fun m : Nat => Eq (lineRank Nat.zero u Nat.zero.succ)
                ((archiveStatePairBudget m).add m.pred)) size
              (congrArg (fun n : Nat => (archiveStatePairBudget n.succ).add u) (Nat.zero_add u))
          False.elim (Nat.not_le_of_lt early
            (Eq.subst (motive := fun n => Nat.le n k) last deep)))
        (fun _ _ _ _ _ _ _ hr => notNone hr))
      (fun p => Nat.casesOn (motive := fun p => E p.succ d u .compare) p
        (Nat.casesOn (motive := fun d => E Nat.zero.succ d u .compare) d
          (fun _ _ _ _ _ _ hr => False.elim (comparesLowPlaces hr))
          (fun _ _ _ _ _ _ _ hr => False.elim (comparesLowPlaces hr)))
        (fun _ _ _ _ _ _ hl _ => notNone hl)))
    a) h1 h2 deep

private theorem coveredEdges {N k : Nat} {x y : ArchiveLine N} (pair : lineCovers k x y)
    (early : Nat.lt k ((archiveStatePairBudget N).add N.pred)) (a : ArchiveLineAction) :
    lineEdge k x y a :=
  pair.elim fun d h =>
    have reach : Eq (x.below.add (y.above.add d.succ)) N :=
      (congrArg x.below.add (Nat.add_comm y.above d.succ)).trans
        ((Nat.add_assoc x.below d.succ y.above).symm.trans
          ((congrArg (fun b : Nat => b.add y.above) h.left).trans y.total))
    have high : Eq ((x.below.add d.succ).add y.above) N :=
      (congrArg (fun b : Nat => b.add y.above) h.left).trans y.total
    have edge := placeEdges reach high h.right early a
    have sameX : Eq (ArchiveLine.mk x.below (y.above.add d.succ) reach) x := ArchiveLine.ext rfl
    have sameY : Eq (ArchiveLine.mk (x.below.add d.succ) y.above high) y :=
      ArchiveLine.ext h.left
    Eq.subst (motive := fun x => lineEdge k x y a) sameX
      (Eq.subst (motive := fun y => lineEdge k _ y a) sameY edge)

private theorem coveredSymmetric {N k : Nat} {x y : ArchiveLine N} (h : lineCovered k x y) :
    lineCovered k y x :=
  h.elim (fun same => Or.inl same.symm)
    (fun pair => pair.elim (fun below => Or.inr (Or.inr below))
      (fun above => Or.inr (Or.inl above)))

/-- One less than the number of unordered pairs of distinct places. -/
private theorem budgetPred (M : Nat) : Eq (archiveStatePairBudget M.succ.succ).pred
    ((archiveStatePairBudget M.succ).add M) :=
  congrArg Nat.pred (Nat.add_comm M.succ (archiveStatePairBudget M.succ))

/-- The two ends of the line, given by their positions in the list of starts. -/
def archiveLineAllowed (N : Nat) (x : ArchiveLine N) : Prop :=
  Exists (fun i => Eq (archiveStartAt (archiveLineStarts N) i) (Option.some x))

private theorem allowedIsEnd {N : Nat} {x : ArchiveLine N} (h : archiveLineAllowed N x) :
    Or (Eq (ArchiveLine.mk Nat.zero N (Nat.zero_add N)) x) (Eq (ArchiveLine.mk N Nat.zero rfl) x) :=
  h.elim fun i hi => (Nat.casesOn (motive := fun i =>
      Eq (archiveStartAt (archiveLineStarts N) i) (Option.some x) →
        Or (Eq (ArchiveLine.mk Nat.zero N (Nat.zero_add N)) x)
          (Eq (ArchiveLine.mk N Nat.zero rfl) x)) i
    (fun h => Or.inl (congrArg (fun o : Option (ArchiveLine N) => o.getD x) h))
    (fun i => Nat.casesOn (motive := fun i =>
        Eq (archiveStartAt (archiveLineStarts N) i.succ) (Option.some x) →
          Or (Eq (ArchiveLine.mk Nat.zero N (Nat.zero_add N)) x)
            (Eq (ArchiveLine.mk N Nat.zero rfl) x)) i
      (fun h => Or.inr (congrArg (fun o : Option (ArchiveLine N) => o.getD x) h))
      (fun _ h => notNone h))) hi

private theorem endsCovered (M : Nat) : lineCovered Nat.zero
    (ArchiveLine.mk Nat.zero M.succ (Nat.zero_add M.succ)) (ArchiveLine.mk M.succ Nat.zero rfl) :=
  Or.inr (Or.inl (Exists.intro M (And.intro (Nat.zero_add M.succ)
    (Nat.le_of_eq ((congrArg (fun e : Bool => (archiveStatePairBudget Nat.zero.succ).add
      (Bool.rec (motive := fun _ => Nat) Nat.zero Nat.zero e)) (Eq.refl (archiveEven M.succ))).trans
      (Bool.rec (motive := fun e => Eq ((archiveStatePairBudget Nat.zero.succ).add
        (Bool.rec (motive := fun _ => Nat) Nat.zero Nat.zero e)) Nat.zero) rfl rfl
        (archiveEven M.succ)))))))

/-- No record shorter than the number of unordered pairs of distinct places is ambiguous. -/
theorem archive_line_no_short_ambiguity (M : Nat) :
    Not (allowedReplayAmbiguityWithin (archiveLineStep (N := M.succ)) archiveLineCost
      (fun _ _ => Bool.true)
      (archiveLineAllowed M.succ) (archiveStatePairBudget M.succ.succ).pred) :=
  noReplayAmbiguityWithin_of_depthCoverage archiveLineStep archiveLineCost
      (fun _ _ => Bool.true) archiveUnitReading_iff
    (archiveLineAllowed M.succ) _ lineCovered
    (fun _ _ hx hy => (allowedIsEnd hx).elim
      (fun ex => (allowedIsEnd hy).elim (fun ey => Or.inl (ex.symm.trans ey))
        (fun ey => Eq.subst (motive := fun x => lineCovered Nat.zero x _) ex
          (Eq.subst (motive := lineCovered Nat.zero _) ey (endsCovered M))))
      (fun ex => (allowedIsEnd hy).elim
        (fun ey => Eq.subst (motive := fun x => lineCovered Nat.zero x _) ex
          (Eq.subst (motive := lineCovered Nat.zero _) ey (coveredSymmetric (endsCovered M))))
        (fun ey => Or.inl (ex.symm.trans ey))))
    (fun k _ _ a l r early covered hl hr _ =>
      have early : Nat.lt k ((archiveStatePairBudget M.succ).add M) :=
        Eq.subst (motive := Nat.lt k) (budgetPred M) early
      covered.elim
        (fun same => And.intro (congrArg (fun z => archiveLineCost z a) same)
          (Or.inl (congrArg (fun o : Option (PProd (ArchiveLine M.succ) Unit) => (o.getD l).fst)
            (hl.symm.trans ((congrArg (fun z => archiveLineStep z a) same).trans hr)))))
        (fun pair => pair.elim (fun below => coveredEdges below early a l r hl hr)
          (fun above =>
            let edge := coveredEdges above early a r l hr hl
            And.intro edge.left.symm (coveredSymmetric edge.right))))

private def lineReach {N : Nat} (x y : ArchiveLine N) : Prop :=
  ArchivePairReachable archiveLineStep archiveLineCost (archiveLineStarts N) x y

/-- The pair of places `p` and `p + d + 1` with `u` places above is reachable. -/
private def spreadReached (N p u d : Nat) : Prop :=
  ∀ (h1 : Eq (p.add (u.add d.succ)) N) (h2 : Eq ((p.add d.succ).add u) N),
    lineReach (ArchiveLine.mk p (u.add d.succ) h1) (ArchiveLine.mk (p.add d.succ) u h2)

private theorem reachStep {N : Nat} {x y x' y' : ArchiveLine N} (a : ArchiveLineAction)
    (reached : lineReach x y)
    (hx : Eq (archiveLineStep x a) (Option.some ⟨x', Unit.unit⟩))
    (hy : Eq (archiveLineStep y a) (Option.some ⟨y', Unit.unit⟩)) : lineReach x' y' :=
  archivePairReachable_step archiveLineStep archiveLineCost reached hx hy rfl

private theorem reachAs {N : Nat} {x y x' y' : ArchiveLine N} (reached : lineReach x y)
    (hx : Eq x.below x'.below) (hy : Eq y.below y'.below) : lineReach x' y' :=
  Eq.subst (motive := fun x => lineReach x y') (ArchiveLine.ext hx)
    (Eq.subst (motive := lineReach x) (ArchiveLine.ext hy) reached)

private theorem shiftTotal {p a : Nat} {N : Nat} (h : Eq (p.add a.succ) N) :
    Eq (p.succ.add a) N := (Nat.succ_add p a).trans h

private theorem unshiftTotal {p a : Nat} {N : Nat} (h : Eq (p.succ.add a) N) :
    Eq (p.add a.succ) N := (Nat.succ_add p a).symm.trans h

private theorem chosen {legal : Bool} {N : Nat} {result : Option (PProd (ArchiveLine N) Unit)}
    (h : Eq legal Bool.true) : Eq (archiveLineWhen legal result) result :=
  congrArg (fun b => archiveLineWhen b result) h

/-- Moving down along pairs at one distance. -/
private theorem descend {N p u d : Nat} (from_ : spreadReached N p.succ u d) :
    spreadReached N p u.succ d :=
  fun h1 h2 =>
    have g1 : Eq (p.succ.add (u.add d.succ)) N :=
      shiftTotal ((congrArg p.add (Nat.succ_add u d.succ)).symm.trans h1)
    have g2 : Eq ((p.succ.add d.succ).add u) N :=
      (congrArg (fun b : Nat => b.add u) (Nat.succ_add p d.succ)).trans (shiftTotal h2)
    reachAs (reachStep .down (from_ g1 g2) rfl rfl) rfl (Nat.succ_add p d)

/-- Moving up along pairs at one distance. -/
private theorem ascend {N p u d : Nat} (from_ : spreadReached N p u.succ d) :
    spreadReached N p.succ u d :=
  fun h1 h2 =>
    have g1 : Eq (p.add (u.succ.add d.succ)) N :=
      (congrArg p.add (Nat.succ_add u d.succ)).trans (unshiftTotal h1)
    have g2 : Eq ((p.add d.succ).add u.succ) N :=
      unshiftTotal ((congrArg (fun b : Nat => b.add u) (Nat.succ_add p d.succ)).symm.trans h2)
    reachAs (reachStep .up (from_ g1 g2) rfl rfl) rfl (Nat.succ_add p d.succ).symm

private theorem descendAll {N d : Nat} (u : Nat) :
    ∀ p, spreadReached N (p.add u) Nat.zero d → spreadReached N p u d :=
  Nat.rec (motive := fun u => ∀ p, spreadReached N (p.add u) Nat.zero d → spreadReached N p u d)
    (fun _ h => h)
    (fun u ih p h => descend (ih p.succ (Eq.subst (motive := fun q => spreadReached N q Nat.zero d)
      (Nat.succ_add p u).symm h))) u

private theorem ascendAll {N d : Nat} (p : Nat) :
    ∀ u, spreadReached N Nat.zero (u.add p) d → spreadReached N p u d :=
  Nat.rec (motive := fun p => ∀ u, spreadReached N Nat.zero (u.add p) d → spreadReached N p u d)
    (fun _ h => h)
    (fun p ih u h => ascend (ih u.succ (Eq.subst (motive := fun q => spreadReached N Nat.zero q d)
      (Nat.succ_add u p).symm h))) p

private theorem levelReached (N e : Nat) :
    ∀ p u d, Eq (p.add u) e → spreadReached N p u d :=
  Nat.rec (motive := fun e => ∀ p u d, Eq (p.add u) e → spreadReached N p u d)
    (fun p u d zero =>
      have pZero : Eq p Nat.zero := Nat.eq_zero_of_add_eq_zero_left
        ((Nat.add_comm u p).trans zero)
      have uZero : Eq u Nat.zero := Nat.eq_zero_of_add_eq_zero_left zero
      Eq.subst (motive := fun p => spreadReached N p u d) pZero.symm
        (Eq.subst (motive := fun u => spreadReached N Nat.zero u d) uZero.symm (fun _ h2 =>
          reachAs (archivePairReachable_start (starts := archiveLineStarts N) (i := Nat.zero)
            (j := Nat.zero.succ) archiveLineStep archiveLineCost rfl rfl) rfl h2.symm)))
    (fun e ih p u d level =>
      (Bool.rec (motive := fun b => Eq (archiveEven d.succ) b → spreadReached N p u d)
        (fun odd => descendAll u p (Eq.subst (motive := fun q => spreadReached N q Nat.zero d)
          level.symm (fun h1 h2 =>
            have g1 : Eq (e.add (Nat.zero.add d.succ.succ)) N := unshiftTotal h1
            have g2 : Eq ((e.add d.succ.succ).add Nat.zero) N :=
              (Nat.succ_add e d.succ).symm.trans h2
            have legal : Eq (archiveEven (Nat.zero.add d.succ).succ) Bool.true :=
              (congrArg (fun n : Nat => archiveEven n.succ) (Nat.zero_add d.succ)).trans
                (congrArg Bool.not odd)
            reachAs (reachStep .top (ih e Nat.zero d.succ rfl g1 g2) (chosen legal) rfl) rfl
              (Nat.succ_add e d.succ).symm)))
        (fun even => ascendAll p u (Eq.subst (motive := fun q => spreadReached N Nat.zero q d)
          ((Nat.add_comm u p).trans level).symm (fun h1 h2 =>
            have g1 : Eq (Nat.zero.add (e.add d.succ.succ)) N :=
              (congrArg Nat.zero.add (Nat.succ_add e d.succ)).symm.trans h1
            have g2 : Eq ((Nat.zero.add d.succ.succ).add e) N := shiftTotal h2
            have legal : Eq (archiveEven (Nat.zero.add d.succ)) Bool.true :=
              (congrArg archiveEven (Nat.zero_add d.succ)).trans even
            reachAs (reachStep .bottom (ih Nat.zero e d.succ (Nat.zero_add e) g1 g2) rfl
              (chosen legal)) rfl rfl)))
        (archiveEven d.succ)) rfl) e

/-- No exact decoder exists: the two lowest places are synchronously reachable and `compare`
    has different costs there. -/
theorem archive_line_not_recoverable (M : Nat) :
    Not (HasExactArchiveDecoder (archiveLineStep (N := M.succ)) archiveLineCost
      (fun _ _ => Bool.true)
      (archiveLineStarts M.succ)) :=
  fun decoder =>
    have h1 : Eq (Nat.zero.add (M.add Nat.zero.succ)) M.succ := Nat.zero_add M.succ
    have h2 : Eq ((Nat.zero.add Nat.zero.succ).add M) M.succ :=
      (Nat.succ_add Nat.zero M).trans (congrArg Nat.succ (Nat.zero_add M))
    have equal : Eq Int.zero Int.one :=
      (exact_archive_decoder_iff_reachable_edges archiveLineStep archiveLineCost
          (fun _ _ => Bool.true)
        archiveUnitReading_iff (archiveLineStarts M.succ)).mp decoder _ _
        (levelReached M.succ M Nat.zero M Nat.zero (Nat.zero_add M) h1 h2) .compare
        ⟨_, Unit.unit⟩ ⟨_, Unit.unit⟩ rfl rfl rfl
    Nat.succ_ne_zero Nat.zero (Int.ofNat_inj.mp equal).symm

/-- The places from `p` on, when `u` places lie above `p`. -/
def archiveLinePlacesFrom {N : Nat} (u : Nat) : ∀ p : Nat, Eq (p.add u) N → List (ArchiveLine N) :=
  Nat.rec (motive := fun u => ∀ p : Nat, Eq (p.add u) N → List (ArchiveLine N))
    (fun p h => List.cons ⟨p, Nat.zero, h⟩ List.nil)
    (fun u rest p h => List.cons ⟨p, u.succ, h⟩
      (rest p.succ ((Nat.succ_add p u).trans h))) u

/-- All places in order. -/
def archiveLinePlaces (N : Nat) : List (ArchiveLine N) :=
    archiveLinePlacesFrom N Nat.zero (Nat.zero_add N)

private theorem archiveLinePlacesFrom_length {N : Nat} (u : Nat) :
    ∀ p h, Eq (archiveLinePlacesFrom (N := N) u p h).length u.succ :=
  Nat.rec (motive := fun u => ∀ p h, Eq (archiveLinePlacesFrom (N := N) u p h).length u.succ)
    (fun _ _ => rfl) (fun _ ih _ _ => congrArg Nat.succ (ih _ _)) u

/-- The list of all places has length `N + 1`. -/
theorem archiveLinePlaces_length (N : Nat) : Eq (archiveLinePlaces N).length N.succ :=
    archiveLinePlacesFrom_length N _ _

private theorem archiveLinePlacesFrom_lookup {N : Nat} (u : Nat) : ∀ p h (x : ArchiveLine N)
    (j : Nat),
    Eq x.below (p.add j) → Eq (archiveStartAt (archiveLinePlacesFrom u p h) j) (Option.some x) :=
  Nat.rec (motive := fun u => ∀ p h (x : ArchiveLine N) (j : Nat),
      Eq x.below (p.add j) → Eq (archiveStartAt (archiveLinePlacesFrom u p h) j) (Option.some x))
    (fun p h x j => Nat.casesOn (motive := fun j => Eq x.below (p.add j) →
        Eq (archiveStartAt (archiveLinePlacesFrom Nat.zero p h) j) (Option.some x)) j
      (fun at_ => congrArg Option.some (ArchiveLine.ext at_.symm))
      (fun j at_ =>
        have over : Eq (p.add (j.add x.above).succ) (p.add Nat.zero) :=
          (((congrArg p.add (Nat.succ_add j x.above)).symm.trans
            (Nat.add_assoc p j.succ x.above).symm).trans
              (congrArg (fun b : Nat => b.add x.above) at_).symm).trans (x.total.trans h.symm)
        False.elim (Nat.succ_ne_zero _ (Nat.add_left_cancel over))))
    (fun u ih p h x j => Nat.casesOn (motive := fun j => Eq x.below (p.add j) →
        Eq (archiveStartAt (archiveLinePlacesFrom u.succ p h) j) (Option.some x)) j
      (fun at_ => congrArg Option.some (ArchiveLine.ext at_.symm))
      (fun j at_ => ih p.succ _ x j (at_.trans (Nat.succ_add p j).symm))) u

/-- Every place is listed. -/
theorem archiveLinePlaces_complete {N : Nat} (x : ArchiveLine N) :
    Exists (fun i => Eq (archiveStartAt (archiveLinePlaces N) i) (Option.some x)) :=
  Exists.intro x.below (archiveLinePlacesFrom_lookup N Nat.zero _ x x.below
      (Nat.zero_add x.below).symm)

private theorem archiveLinePlacesFrom_position {N : Nat} (u : Nat) :
    ∀ p h (x : ArchiveLine N) (j : Nat),
      Eq (archiveStartAt (archiveLinePlacesFrom u p h) j) (Option.some x) →
        Eq x.below (p.add j) :=
  have same {x y : ArchiveLine N} (h : Eq (Option.some y) (Option.some x)) : Eq x.below y.below :=
    congrArg (fun o : Option (ArchiveLine N) => (o.getD x).below) h.symm
  Nat.rec (motive := fun u => ∀ p h (x : ArchiveLine N) (j : Nat),
      Eq (archiveStartAt (archiveLinePlacesFrom u p h) j) (Option.some x) → Eq x.below (p.add j))
    (fun p h x j => Nat.casesOn (motive := fun j =>
        Eq (archiveStartAt (archiveLinePlacesFrom Nat.zero p h) j) (Option.some x) →
          Eq x.below (p.add j)) j
      (fun found => same found) (fun _ missing => notNone missing))
    (fun u ih p h x j => Nat.casesOn (motive := fun j =>
        Eq (archiveStartAt (archiveLinePlacesFrom u.succ p h) j) (Option.some x) →
          Eq x.below (p.add j)) j
      (fun found => same found)
      (fun j found => (ih p.succ _ x j found).trans (Nat.succ_add p j))) u

/-- No place is listed twice. -/
theorem archiveLinePlaces_injective {N : Nat} (i j : Nat) (x : ArchiveLine N)
    (hi : Eq (archiveStartAt (archiveLinePlaces N) i) (Option.some x))
    (hj : Eq (archiveStartAt (archiveLinePlaces N) j) (Option.some x)) : Eq i j :=
  Nat.add_left_cancel ((archiveLinePlacesFrom_position N Nat.zero _ x i hi).symm.trans
    (archiveLinePlacesFrom_position N Nat.zero _ x j hj))

/-- Equality test for places. -/
def sameArchivePlace {N : Nat} (x y : ArchiveLine N) : Bool := Nat.beq x.below y.below

/-- The test holds exactly for equal places. -/
theorem sameArchivePlace_iff {N : Nat} (x y : ArchiveLine N) :
    Iff (Eq (sameArchivePlace x y) Bool.true) (Eq x y) :=
  Iff.intro (fun h => ArchiveLine.ext (Nat.eq_of_beq_eq_true h))
    (fun h => Eq.subst (motive := fun y => Eq (sameArchivePlace x y) Bool.true) h
        (Nat.beq_refl x.below))

/-- The five actions in order. -/
def archiveLineActions : List ArchiveLineAction :=
  List.cons .up (List.cons .down (List.cons .top (List.cons .bottom
    (List.cons .compare List.nil))))

/-- Every action is listed. -/
theorem archiveLineActions_complete (a : ArchiveLineAction) :
    Exists (fun i => Eq (archiveStartAt archiveLineActions i) (Option.some a)) :=
  ArchiveLineAction.rec (motive := fun a =>
      Exists (fun i => Eq (archiveStartAt archiveLineActions i) (Option.some a)))
    (Exists.intro Nat.zero rfl) (Exists.intro Nat.zero.succ rfl)
    (Exists.intro Nat.zero.succ.succ rfl) (Exists.intro Nat.zero.succ.succ.succ rfl)
    (Exists.intro Nat.zero.succ.succ.succ.succ rfl) a

/-- On the line with `n = M + 2` places, five actions and a constant reading, some record of length
    at most `n(n-1)/2` replays from the two ends with different costs, and no shorter record
    does. -/
theorem archive_line_attains_pair_budget (M : Nat) :
    And (allowedReplayAmbiguityWithin (archiveLineStep (N := M.succ)) archiveLineCost
      (fun _ _ => Bool.true)
        (archiveLineAllowed M.succ) (archiveStatePairBudget M.succ.succ))
      (Not (allowedReplayAmbiguityWithin (archiveLineStep (N := M.succ)) archiveLineCost
      (fun _ _ => Bool.true)
        (archiveLineAllowed M.succ) (archiveStatePairBudget M.succ.succ).pred)) :=
  And.intro
    ((exact_archive_decoder_or_short_ambiguity archiveLineStep archiveLineCost
        (fun _ _ => Bool.true) sameArchivePlace
        sameArchivePlace_iff archiveUnitReading_iff archiveLineActions (archiveLineStarts M.succ)
            (archiveLinePlaces M.succ)
        archiveLineActions_complete archiveLinePlaces_complete).elim
      (fun decoder => False.elim (archive_line_not_recoverable M decoder))
      (fun found => found.elim fun hit h => h.left.elim fun x hx => hx.elim fun y hy =>
        hy.elim fun a ha => ha.elim fun b runs =>
        Exists.intro x (Exists.intro y (And.intro (Exists.intro hit.leftStart runs.left)
          (And.intro (Exists.intro hit.rightStart runs.right.left)
            (Exists.intro hit.archive (Exists.intro a (Exists.intro b
              (And.intro ((double_le_pairs_iff hit.archive.length M.succ.succ).mp
                (Eq.subst (motive := fun n : Nat => Nat.le
                    (hit.archive.length.add hit.archive.length) (n.mul n.pred))
                  (archiveLinePlaces_length M.succ) h.right.right.left)) runs.right.right)))))))))
    (archive_line_no_short_ambiguity M)

/-- The bound `n(n-1)/2` is best possible for every number `n ≥ 2` of states, already with five
    actions and a constant reading: some system with exactly `n` states, listed
    without repetition, has two runs from allowed starts with the same record and different costs,
    and the shortest such record has length exactly `n(n-1)/2`. -/
theorem five_actions_attain_pair_budget (n : Nat) (h : Nat.le Nat.zero.succ.succ n) :
    Exists (fun State : Type => Exists (fun step : State → ArchiveLineAction →
        Option (PProd State Unit) => Exists (fun cost : State → ArchiveLineAction → Int =>
      Exists (fun starts : List State => Exists (fun states : List State =>
        And (∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x)))
          (And (∀ i j x, Eq (archiveStartAt states i) (Option.some x) →
              Eq (archiveStartAt states j) (Option.some x) → Eq i j)
            (And (Eq states.length n)
            (And (allowedReplayAmbiguityWithin step cost (fun _ _ => Bool.true)
                (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
                (archiveStatePairBudget n))
              (Not (allowedReplayAmbiguityWithin step cost (fun _ _ => Bool.true)
                (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
                (archiveStatePairBudget n).pred)))))))))) :=
  (Nat.le.dest h).elim fun M size =>
    have places : Eq M.succ.succ n :=
      ((Nat.succ_add Nat.zero.succ M).trans (congrArg Nat.succ ((Nat.succ_add Nat.zero M).trans
        (congrArg Nat.succ (Nat.zero_add M))))).symm.trans size
    Exists.intro (ArchiveLine M.succ) (Exists.intro archiveLineStep (Exists.intro archiveLineCost
      (Exists.intro (archiveLineStarts M.succ) (Exists.intro (archiveLinePlaces M.succ)
        (And.intro archiveLinePlaces_complete (And.intro archiveLinePlaces_injective (And.intro
            ((archiveLinePlaces_length M.succ).trans places)
          (Eq.subst (motive := fun n => And
              (allowedReplayAmbiguityWithin (archiveLineStep (N := M.succ)) archiveLineCost
                (fun _ _ => Bool.true) (archiveLineAllowed M.succ) (archiveStatePairBudget n))
              (Not (allowedReplayAmbiguityWithin (archiveLineStep (N := M.succ)) archiveLineCost
                (fun _ _ => Bool.true) (archiveLineAllowed M.succ)
                    (archiveStatePairBudget n).pred)))
            places (archive_line_attains_pair_budget M)))))))))

end Omega.Computability
