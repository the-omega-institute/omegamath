/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchiveClockLine
public import OmegaMath.Computability.ArchiveClockListing
import all OmegaMath.Computability.ArchiveClockApproximation
import all OmegaMath.Computability.ArchiveClockSearch
import all OmegaMath.Computability.ArchiveClockWitness
import all OmegaMath.Computability.ArchiveClockPairBudget

/-! Omega original.

A system with seven actions and a constant reading whose states are `k` wing places, the allowed
starts, and `m` line places. Its shortest ambiguous record starts from the two ends of the wing,
and this pair is the 1 in its length `1 + km + m(m-1)/2`. It then meets the `km` pairs of a wing
place and a line place, one line place after the other. At last it enters the line at its two ends
and meets all `m(m-1)/2` pairs of line places. Here it is shown that no shorter record is
ambiguous.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability
open Omega

/-! ### The system -/

/-- The states: `K + 1` wing places, which are the allowed starts, and `N + 1` line places. -/
inductive ArchiveWing (K N : Nat) where
  | wing (a : ArchiveLine K)
  | line (x : ArchiveLine N)

/-- The seven actions: the five actions of the line, a move along the wing, and the entry to the
    line. -/
inductive ArchiveWingAction where
  | line (a : ArchiveLineAction)
  | next
  | enter

/-- Move from one kind of place to a state, with the constant reading. -/
def archiveWingGo {K N M : Nat} (f : ArchiveLine M → ArchiveWing K N)
    (o : Option (PProd (ArchiveLine M) Unit)) : Option (PProd (ArchiveWing K N) Unit) :=
  Option.map (fun r => ⟨f r.fst, Unit.unit⟩) o

/-- The given state if the number is zero, and no state otherwise. -/
def archiveWingAt {K N : Nat} (distance : Nat) (s : ArchiveWing K N) :
    Option (PProd (ArchiveWing K N) Unit) :=
  Nat.casesOn (motive := fun _ => Option (PProd (ArchiveWing K N) Unit)) distance
    (Option.some ⟨s, Unit.unit⟩) (fun _ => Option.none)

/-- The transitions. On the line the five line actions act as in `archiveLineStep`, `next` keeps
    every place and `enter` is legal at the top place, which it keeps. On the wing `next` moves one
    place up, `up` sends the top place to the lowest wing place, and `enter` keeps the lowest place
    and sends the top place to the lowest line place. If the line has only one place, `compare` is
    also legal at the top of the wing. All other moves are illegal and the reading is constant. -/
def archiveWingStep {K N : Nat} (s : ArchiveWing K N) (action : ArchiveWingAction) :
    Option (PProd (ArchiveWing K N) Unit) :=
  ArchiveWing.casesOn (motive := fun _ => Option (PProd (ArchiveWing K N) Unit)) s
    (fun a => ArchiveWingAction.casesOn
      (motive := fun _ => Option (PProd (ArchiveWing K N) Unit)) action
      (fun b => b.choose (archiveWingAt a.above (.wing (archiveLineBottom K)))
        Option.none Option.none Option.none
        (Nat.casesOn (motive := fun _ => Option (PProd (ArchiveWing K N) Unit)) N
          (archiveWingAt a.above (.wing a)) (fun _ => Option.none)))
      (archiveWingGo .wing (archiveLineUp a))
      (Nat.casesOn (motive := fun _ => Option (PProd (ArchiveWing K N) Unit)) a.below
        (Option.some ⟨.wing a, Unit.unit⟩)
        (fun _ => archiveWingAt a.above (.line (archiveLineBottom N)))))
    (fun x => ArchiveWingAction.casesOn
      (motive := fun _ => Option (PProd (ArchiveWing K N) Unit)) action
      (fun b => archiveWingGo .line (archiveLineStep x b))
      (Option.some ⟨.line x, Unit.unit⟩)
      (archiveWingAt x.above (.line x)))

/-- Only `compare` costs something: one on the wing, and the same as before on the line. -/
def archiveWingCost {K N : Nat} (s : ArchiveWing K N) (action : ArchiveWingAction) : Int :=
  ArchiveWingAction.casesOn (motive := fun _ => Int) action
    (fun b => ArchiveWing.casesOn (motive := fun _ => Int) s
      (fun _ => b.choose Int.zero Int.zero Int.zero Int.zero Int.one)
      (fun x => archiveLineCost x b)) Int.zero Int.zero

/-- The wing places are the allowed starts. -/
def archiveWingStarts (K N : Nat) : List (ArchiveWing K N) :=
  List.map ArchiveWing.wing (archiveLinePlaces K)

/-- All states. -/
def archiveWingStates (K N : Nat) : List (ArchiveWing K N) :=
  (archiveWingStarts K N).append (List.map ArchiveWing.line (archiveLinePlaces N))

/-! ### The depth of a pair -/

private def wingCount (K N : Nat) : Nat := K.succ.mul N.succ

/-- The depth of a wing place and a line place: the line place counts first. -/
private def wingRank {K N : Nat} (a : ArchiveLine K) (x : ArchiveLine N) : Nat :=
  ((K.succ.mul x.below).add a.below).succ

private def linePairs {K N : Nat} (D : Nat) (x y : ArchiveLine N) : Prop :=
  Or (Eq x y) (Exists (fun j : Nat => And (Nat.le ((wingCount K N).add j.succ) D)
    (Or (lineCovers j x y) (lineCovers j y x))))

private def wingCovered {K N : Nat} (D : Nat) (s t : ArchiveWing K N) : Prop :=
  ArchiveWing.casesOn (motive := fun _ => Prop) s
    (fun a => ArchiveWing.casesOn (motive := fun _ => Prop) t (fun _ => True)
      (fun x => Nat.le (wingRank a x) D))
    (fun x => ArchiveWing.casesOn (motive := fun _ => Prop) t
      (fun a => Nat.le (wingRank a x) D) (fun y => linePairs (K := K) D x y))

private theorem wingCovered_symm {K N D : Nat} {s t : ArchiveWing K N}
    (h : wingCovered D s t) : wingCovered D t s :=
  ArchiveWing.casesOn (motive := fun s => wingCovered D s t → wingCovered D t s) s
    (fun _ => ArchiveWing.casesOn (motive := fun t => wingCovered D (.wing _) t →
        wingCovered D t (.wing _)) t (fun _ h => h) (fun _ h => h))
    (fun _ => ArchiveWing.casesOn (motive := fun t => wingCovered D (.line _) t →
        wingCovered D t (.line _)) t (fun _ h => h)
      (fun _ h => h.elim (fun same => Or.inl same.symm) (fun found => found.elim fun j hj =>
        Or.inr (Exists.intro j (And.intro hj.left (hj.right.elim Or.inr Or.inl)))))) h

private theorem wingCovered_refl {K N D : Nat} (s : ArchiveWing K N) : wingCovered D s s :=
  ArchiveWing.casesOn (motive := fun s => wingCovered D s s) s (fun _ => True.intro)
    (fun _ => Or.inl rfl)

private theorem goSome {K N M : Nat} {f : ArchiveLine M → ArchiveWing K N}
    {o : Option (PProd (ArchiveLine M) Unit)} {r : PProd (ArchiveWing K N) Unit}
    (h : Eq (archiveWingGo f o) (Option.some r)) :
    Exists (fun y : PProd (ArchiveLine M) Unit =>
      And (Eq o (Option.some y)) (Eq (f y.fst) r.fst)) :=
  Option.casesOn (motive := fun o => Eq (archiveWingGo f o) (Option.some r) →
      Exists (fun y : PProd (ArchiveLine M) Unit =>
        And (Eq o (Option.some y)) (Eq (f y.fst) r.fst))) o
    (fun no => notNone no)
    (fun y h => Exists.intro y (And.intro rfl (congrArg
      (fun o : Option (PProd (ArchiveWing K N) Unit) => (o.getD ⟨f y.fst, Unit.unit⟩).fst) h))) h

private theorem atSome {K N distance : Nat} {s : ArchiveWing K N}
    {r : PProd (ArchiveWing K N) Unit}
    (h : Eq (archiveWingAt distance s) (Option.some r)) :
    And (Eq distance Nat.zero) (Eq s r.fst) :=
  Nat.casesOn (motive := fun d => Eq (archiveWingAt d s) (Option.some r) →
      And (Eq d Nat.zero) (Eq s r.fst)) distance
    (fun h => And.intro rfl (congrArg
      (fun o : Option (PProd (ArchiveWing K N) Unit) => (o.getD ⟨s, Unit.unit⟩).fst) h))
    (fun _ no => notNone no) h

private theorem someState {K N : Nat} {s : ArchiveWing K N} {r : PProd (ArchiveWing K N) Unit}
    (h : Eq (Option.some (PProd.mk s Unit.unit)) (Option.some r)) : Eq s r.fst :=
  congrArg (fun o : Option (PProd (ArchiveWing K N) Unit) => (o.getD ⟨s, Unit.unit⟩).fst) h

private theorem coveredAs {K N D : Nat} {s t s' t' : ArchiveWing K N} (hs : Eq s s') (ht : Eq t t')
    (h : wingCovered D s t) : wingCovered D s' t' :=
  Eq.subst (motive := fun z => wingCovered D z t') hs
    (Eq.subst (motive := wingCovered D s) ht h)

private theorem topBelow {N : Nat} (x : ArchiveLine N) (top : Eq x.above Nat.zero) :
    Eq x.below N :=
  (congrArg x.below.add top).symm.trans x.total

/-- One synchronous step from a pair at depth at most `D`. -/
private def wingEdge {K N : Nat} (D : Nat) (s t : ArchiveWing K N) (action : ArchiveWingAction) :
    Prop :=
  ∀ l r, Eq (archiveWingStep s action) (Option.some l) →
    Eq (archiveWingStep t action) (Option.some r) →
    And (Eq (archiveWingCost s action) (archiveWingCost t action))
      (wingCovered D.succ l.fst r.fst)

/-- The number of actions before the last one. The record meets one pair more than this. -/
private def wingLimit (K N : Nat) : Nat := (wingCount K N).add (archiveStatePairBudget N.succ)

private theorem upBelow {N : Nat} {x : ArchiveLine N} {y : PProd (ArchiveLine N) Unit}
    (h : Eq (archiveLineUp x) (Option.some y)) : Eq y.fst.below x.below.succ :=
  ArchiveLine.casesOn (motive := fun x => Eq (archiveLineUp x) (Option.some y) →
      Eq y.fst.below x.below.succ) x
    (fun b a => Nat.casesOn (motive := fun a => ∀ t : Eq (b.add a) N,
        Eq (archiveLineUp (ArchiveLine.mk b a t)) (Option.some y) → Eq y.fst.below b.succ) a
      (fun _ no => notNone no)
      (fun _ _ h => congrArg (fun o : Option (PProd (ArchiveLine N) Unit) =>
        (o.getD y).fst.below) h.symm)) h

private theorem endsPair (N : Nat) (x : ArchiveLine N) (top : Eq x.below N) :
    lineCovered Nat.zero (archiveLineBottom N) x :=
  (Nat.casesOn (motive := fun N => ∀ x : ArchiveLine N, Eq x.below N →
      lineCovered Nat.zero (archiveLineBottom N) x) N
    (fun _ top => Or.inl (ArchiveLine.ext top.symm))
    (fun M _ top => Eq.subst (motive := lineCovered Nat.zero (archiveLineBottom M.succ))
      (ArchiveLine.ext (x := ArchiveLine.mk M.succ Nat.zero rfl) top.symm) (endsCovered M))) x top

private theorem lineCovered_pairs {K N D j : Nat} {x y : ArchiveLine N}
    (deep : Nat.le ((wingCount K N).add j.succ) D) (h : lineCovered j x y) :
    linePairs (K := K) D x y :=
  h.elim Or.inl (fun pair => Or.inr (Exists.intro j (And.intro deep pair)))

private theorem mixedLineEdge {K N D : Nat} (a : ArchiveLine K) (x : ArchiveLine N)
    (deep : Nat.le (wingRank a x) D) (early : Nat.lt D (wingLimit K N)) (b : ArchiveLineAction) :
    wingEdge D (.wing a) (.line x) (.line b) :=
  ArchiveLineAction.rec (motive := fun b => wingEdge D (.wing a) (.line x) (.line b))
    (fun _ _ hl hr =>
      let left := atSome hl
      (goSome hr).elim fun _ hy => And.intro rfl (coveredAs left.right hy.right
        (Eq.subst (motive := fun b : Nat => Nat.le ((K.succ.mul b).succ) D.succ)
          (upBelow hy.left).symm (Nat.succ_le_succ
            (Eq.subst (motive := fun b : Nat => Nat.le ((K.succ.mul x.below).add b).succ D)
              (topBelow a left.left) deep)))))
    (fun _ _ no _ => notNone no) (fun _ _ no _ => notNone no) (fun _ _ no _ => notNone no)
    (Nat.casesOn (motive := fun N => ∀ x : ArchiveLine N, Nat.le (wingRank a x) D →
        Nat.lt D (wingLimit K N) → wingEdge D (.wing a) (.line x) (.line .compare)) N
      (fun x deep early _ _ hl _ => False.elim (Nat.not_le_of_lt early
        (Eq.subst (motive := fun b : Nat => Nat.le ((K.succ.mul b).add K).succ D)
          (Nat.eq_zero_of_add_eq_zero_left ((Nat.add_comm x.above x.below).trans x.total))
          (Eq.subst (motive := fun b : Nat => Nat.le ((K.succ.mul x.below).add b).succ D)
            (topBelow a (atSome hl).left) deep))))
      (fun _ _ _ _ _ _ no _ => notNone no) x deep early) b

private theorem mixedEdge {K N D : Nat} (a : ArchiveLine K) (x : ArchiveLine N)
    (deep : Nat.le (wingRank a x) D) (early : Nat.lt D (wingLimit K N))
    (action : ArchiveWingAction) : wingEdge D (.wing a) (.line x) action :=
  ArchiveWingAction.casesOn (motive := fun action => wingEdge D (.wing a) (.line x) action) action
    (mixedLineEdge a x deep early)
    (fun _ _ hl hr => (goSome hl).elim fun _ hy => And.intro rfl
      (coveredAs hy.right (someState hr)
        (Eq.subst (motive := fun b : Nat => Nat.le ((K.succ.mul x.below).add b).succ D.succ)
          (upBelow hy.left).symm (Nat.succ_le_succ deep))))
    (fun l r hl hr =>
      let right := atSome hr
      And.intro rfl (ArchiveLine.casesOn (motive := fun a => Nat.le (wingRank a x) D →
          Eq (archiveWingStep (ArchiveWing.wing (N := N) a) .enter) (Option.some l) →
          wingCovered D.succ l.fst r.fst) a
        (fun b u => Nat.casesOn (motive := fun b => ∀ t : Eq (b.add u) K,
            Nat.le (wingRank (ArchiveLine.mk b u t) x) D →
            Eq (archiveWingStep (ArchiveWing.wing (N := N) (ArchiveLine.mk b u t)) .enter)
              (Option.some l) → wingCovered D.succ l.fst r.fst) b
          (fun t deep hl => coveredAs (s := ArchiveWing.wing (ArchiveLine.mk Nat.zero u t))
            (someState hl) right.right (Nat.le.step deep))
          (fun b t deep hl =>
            let left := atSome hl
            have atTop : Eq b.succ K := (congrArg b.succ.add left.left).symm.trans t
            have rank : Nat.le ((K.succ.mul N).add K).succ D :=
              Eq.subst (motive := fun c : Nat => Nat.le ((K.succ.mul N).add c).succ D) atTop
                (Eq.subst (motive := fun c : Nat => Nat.le ((K.succ.mul c).add b.succ).succ D)
                  (topBelow x right.left) deep)
            coveredAs left.right right.right
              (lineCovered_pairs (K := K) (j := Nat.zero) (Nat.succ_le_succ rank)
                (endsPair N x (topBelow x right.left)))))
        deep hl))

private theorem wingsEdge {K N D : Nat} (a b : ArchiveLine K) (action : ArchiveWingAction) :
    wingEdge (N := N) D (.wing a) (.wing b) action :=
  let Target := fun (l r : PProd (ArchiveWing K N) Unit) => wingCovered D.succ l.fst r.fst
  ArchiveWingAction.casesOn (motive := fun action => wingEdge (N := N) D (.wing a) (.wing b)
      action) action
    (fun c => ArchiveLineAction.rec (motive := fun c => wingEdge (N := N) D (.wing a) (.wing b)
        (.line c))
      (fun _ _ hl hr => And.intro rfl (coveredAs (atSome hl).right (atSome hr).right True.intro))
      (fun _ _ no _ => notNone no) (fun _ _ no _ => notNone no) (fun _ _ no _ => notNone no)
      (Nat.casesOn (motive := fun N => wingEdge (N := N) D (.wing a) (.wing b) (.line .compare)) N
        (fun _ _ hl hr => And.intro rfl
          (coveredAs (atSome hl).right (atSome hr).right True.intro))
        (fun _ _ _ no _ => notNone no)) c)
    (fun _ _ hl hr => (goSome hl).elim fun _ hx => (goSome hr).elim fun _ hy =>
      And.intro rfl (coveredAs hx.right hy.right True.intro))
    (fun l r hl hr => And.intro rfl
      (ArchiveLine.casesOn (motive := fun a =>
          Eq (archiveWingStep (ArchiveWing.wing (N := N) a) .enter) (Option.some l) →
          Target l r) a
        (fun p u => Nat.casesOn (motive := fun p => ∀ t : Eq (p.add u) K,
            Eq (archiveWingStep (ArchiveWing.wing (N := N) (ArchiveLine.mk p u t)) .enter)
              (Option.some l) → Target l r) p
          (fun t hl => ArchiveLine.casesOn (motive := fun b =>
              Eq (archiveWingStep (ArchiveWing.wing (N := N) b) .enter) (Option.some r) →
              Target l r) b
            (fun q v => Nat.casesOn (motive := fun q => ∀ t : Eq (q.add v) K,
                Eq (archiveWingStep (ArchiveWing.wing (N := N) (ArchiveLine.mk q v t)) .enter)
                  (Option.some r) → Target l r) q
              (fun _ hr => coveredAs (someState hl) (someState hr) True.intro)
              (fun _ _ hr => coveredAs (s := ArchiveWing.wing (ArchiveLine.mk Nat.zero u t))
                (someState hl) (atSome hr).right (Nat.succ_le_succ (Nat.zero_le D)))) hr)
          (fun _ _ hl => ArchiveLine.casesOn (motive := fun b =>
              Eq (archiveWingStep (ArchiveWing.wing (N := N) b) .enter) (Option.some r) →
              Target l r) b
            (fun q v => Nat.casesOn (motive := fun q => ∀ t : Eq (q.add v) K,
                Eq (archiveWingStep (ArchiveWing.wing (N := N) (ArchiveLine.mk q v t)) .enter)
                  (Option.some r) → Target l r) q
              (fun t hr => coveredAs (t := ArchiveWing.wing (ArchiveLine.mk Nat.zero v t))
                (atSome hl).right (someState hr) (Nat.succ_le_succ (Nat.zero_le D)))
              (fun _ _ hr => coveredAs (atSome hl).right (atSome hr).right (Or.inl rfl))) hr))
        hl))

private theorem budgetEarly {K N D j : Nat} (deep : Nat.le ((wingCount K N).add j.succ) D)
    (early : Nat.lt D (wingLimit K N)) : Nat.lt j ((archiveStatePairBudget N).add N.pred) :=
  have room : Nat.le j.succ.succ (N.add (archiveStatePairBudget N)) :=
    Nat.le_of_add_le_add_left (a := wingCount K N) (Nat.le_trans (Nat.succ_le_succ deep) early)
  Nat.casesOn (motive := fun N => Nat.le j.succ.succ (N.add (archiveStatePairBudget N)) →
      Nat.lt j ((archiveStatePairBudget N).add N.pred)) N
    (fun no => False.elim (Nat.not_succ_le_zero _ no))
    (fun M room => Eq.subst (motive := Nat.le j.succ)
      (Nat.add_comm M (archiveStatePairBudget M.succ))
      (Nat.le_of_succ_le_succ (Eq.subst (motive := Nat.le j.succ.succ)
        (Nat.succ_add M (archiveStatePairBudget M.succ)) room))) room

private theorem linesEdge {K N D j : Nat} {x y : ArchiveLine N} (pair : lineCovers j x y)
    (deep : Nat.le ((wingCount K N).add j.succ) D) (early : Nat.lt D (wingLimit K N))
    (action : ArchiveWingAction) : wingEdge (K := K) D (.line x) (.line y) action :=
  have stay : wingCovered (K := K) D.succ (.line x) (.line y) :=
    Or.inr (Exists.intro j (And.intro (Nat.le.step deep) (Or.inl pair)))
  ArchiveWingAction.casesOn (motive := fun action => wingEdge (K := K) D (.line x) (.line y)
      action) action
    (fun b _ _ hl hr => (goSome hl).elim fun l hx => (goSome hr).elim fun r hy =>
      let edge := coveredEdges pair (budgetEarly deep early) b l r hx.left hy.left
      And.intro edge.left (coveredAs hx.right hy.right
        (lineCovered_pairs (Nat.succ_le_succ deep) edge.right)))
    (fun _ _ hl hr => And.intro rfl (coveredAs (someState hl) (someState hr) stay))
    (fun _ _ hl hr => And.intro rfl (coveredAs (atSome hl).right (atSome hr).right stay))

private theorem wingEdge_symm {K N D : Nat} {s t : ArchiveWing K N} {action : ArchiveWingAction}
    (h : wingEdge D s t action) : wingEdge D t s action :=
  fun l r hl hr =>
    let edge := h r l hr hl
    And.intro edge.left.symm (wingCovered_symm edge.right)

private theorem wingEdge_refl {K N D : Nat} (s : ArchiveWing K N) (action : ArchiveWingAction) :
    wingEdge D s s action :=
  fun l _ hl hr => And.intro rfl (Eq.subst (motive := wingCovered D.succ l.fst)
    (congrArg (fun o : Option (PProd (ArchiveWing K N) Unit) => (o.getD l).fst) (hl.symm.trans hr))
    (wingCovered_refl l.fst))

private theorem wingEdges {K N D : Nat} (early : Nat.lt D (wingLimit K N)) (s t : ArchiveWing K N)
    (covered : wingCovered D s t) (action : ArchiveWingAction) : wingEdge D s t action :=
  ArchiveWing.casesOn (motive := fun s => wingCovered D s t → wingEdge D s t action) s
    (fun a => ArchiveWing.casesOn (motive := fun t => wingCovered D (.wing a) t →
        wingEdge D (.wing a) t action) t
      (fun b _ => wingsEdge a b action) (fun x deep => mixedEdge a x deep early action))
    (fun x => ArchiveWing.casesOn (motive := fun t => wingCovered D (.line x) t →
        wingEdge D (.line x) t action) t
      (fun a deep => wingEdge_symm (mixedEdge a x deep early action))
      (fun _ h => h.elim
        (fun same => Eq.subst (motive := fun y => wingEdge D (.line x) (.line y) action) same
          (wingEdge_refl (.line x) action))
        (fun found => found.elim fun _ hj => hj.right.elim
          (fun pair => linesEdge pair hj.left early action)
          (fun pair => wingEdge_symm (linesEdge pair hj.left early action)))))
    covered

/-- The wing places, given by their positions in the list of starts. -/
def archiveWingAllowed (K N : Nat) (s : ArchiveWing K N) : Prop :=
  Exists (fun i => Eq (archiveStartAt (archiveWingStarts K N) i) (Option.some s))

/-- Every wing place is an allowed start. -/
theorem archiveWing_allowed {K N : Nat} (a : ArchiveLine K) : archiveWingAllowed K N (.wing a) :=
  (archiveStartAt_mem_iff _ _).mp
    (List.mem_map.mpr (Exists.intro a (And.intro (archiveLinePlaces_mem a) rfl)))

/-- The allowed starts are listed without repetition. -/
theorem archiveWingStarts_nodup (K N : Nat) : (archiveWingStarts K N).Nodup :=
  List.Pairwise.map ArchiveWing.wing (fun a _ differ same => differ
      (congrArg (fun s : ArchiveWing K N => ArchiveWing.casesOn (motive := fun _ => ArchiveLine K) s
        (fun b => b) (fun _ => a)) same))
    (archiveLinePlaces_nodup K)

private theorem allowedIsWing {K N : Nat} {s : ArchiveWing K N} (h : archiveWingAllowed K N s) :
    Exists (fun a => Eq (ArchiveWing.wing a) s) :=
  (List.mem_map.mp ((archiveStartAt_mem_iff s _).mpr h)).elim fun a ha =>
    Exists.intro a ha.right

/-- No record of length at most `km + m(m-1)/2` is ambiguous, for `k = K + 1` wing places and
    `m = N + 1` line places. -/
theorem archive_wing_no_short_ambiguity (K N : Nat) :
    Not (allowedReplayAmbiguityWithin (archiveWingStep (K := K) (N := N)) archiveWingCost
      (fun _ _ => Bool.true) (archiveWingAllowed K N)
      ((K.succ.mul N.succ).add (archiveStatePairBudget N.succ))) :=
  noReplayAmbiguityWithin_of_depthCoverage archiveWingStep archiveWingCost
    (fun _ _ => Bool.true) archiveUnitReading_iff (archiveWingAllowed K N) _ wingCovered
    (fun _ _ hs ht => (allowedIsWing hs).elim fun _ ha => (allowedIsWing ht).elim fun _ hb =>
      coveredAs ha hb True.intro)
    (fun _ s t action l r early covered hl hr _ =>
      wingEdges early s t covered action l r hl hr)

end Omega.Computability
