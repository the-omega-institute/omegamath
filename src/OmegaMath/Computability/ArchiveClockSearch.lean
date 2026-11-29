module
prelude
public import OmegaMath.Computability.ArchiveClockWitness

/-! Omega original.

Breadth-first search for ambiguity in a finite archive clock.
-/

noncomputable section

public section

namespace Omega.Computability

open Omega
universe u v w

structure ArchiveMismatch (Action : Type v) (Reading : Type w) where
  leftStart : Nat
  rightStart : Nat
  archive : List (PProd Action Reading)

inductive ArchiveSearchResult (Action : Type v) (Reading : Type w) where
  | exhausted
  | mismatch (witness : ArchiveMismatch Action Reading)
  | fuelExhausted

private structure SearchNode (State : Type u) (Action : Type v) (Reading : Type w) where
  states : PProd State State
  leftStart : Nat
  rightStart : Nat
  reversedArchive : List (PProd Action Reading)

private structure PendingSearch (State : Type u) (Action : Type v) (Reading : Type w) where
  front : List (SearchNode State Action Reading)
  back : List (SearchNode State Action Reading)
  visited : List (PProd State State)

private def reverseOnto {A : Type u} (xs tail : List A) : List A :=
  List.rec (motive := fun _ => List A → List A)
    (fun rest => rest)
    (fun head _ reverseRest rest => reverseRest (List.cons head rest)) xs tail

private def popSearchNode {State : Type u} {Action : Type v} {Reading : Type w}
    (pending : PendingSearch State Action Reading) :
    Option (PProd (SearchNode State Action Reading) (PendingSearch State Action Reading)) :=
  List.casesOn pending.front
    (List.casesOn (reverseOnto pending.back List.nil) Option.none
      (fun node rest => Option.some ⟨node, {pending with front := rest, back := List.nil}⟩))
    (fun node rest => Option.some ⟨node, {pending with front := rest}⟩)

private def visitedPair {State : Type u} (sameState : State → State → Bool)
    (left right : State) (visited : List (PProd State State)) : Bool :=
  List.rec Bool.false
    (fun pair _ found =>
      Bool.or
        (Bool.or (Bool.and (sameState left pair.fst) (sameState right pair.snd))
          (Bool.and (sameState left pair.snd) (sameState right pair.fst)))
        found) visited

private def enqueueSearchNode {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (node : SearchNode State Action Reading)
    (pending : PendingSearch State Action Reading) : PendingSearch State Action Reading :=
  Bool.rec (motive := fun _ => PendingSearch State Action Reading)
    { pending with
      back := List.cons node pending.back
      visited := List.cons ⟨node.states.fst, node.states.snd⟩ pending.visited }
    pending
    (Bool.or (sameState node.states.fst node.states.snd)
      (visitedPair sameState node.states.fst node.states.snd pending.visited))

private def seedSearchAfter {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (left : State) (leftIndex : Nat) (tail : List State)
    (rightIndex : Nat) (pending : PendingSearch State Action Reading) : PendingSearch State Action Reading :=
  List.rec (motive := fun _ => Nat → PendingSearch State Action Reading → PendingSearch State Action Reading)
    (fun _ queue => queue)
    (fun right _ remaining index queue =>
      remaining index.succ
        (enqueueSearchNode sameState ⟨⟨left, right⟩, leftIndex, index, List.nil⟩ queue))
    tail rightIndex pending

private def seedSearchFrom {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (states : List State) (offset : Nat)
    (pending : PendingSearch State Action Reading) : PendingSearch State Action Reading :=
  List.rec (motive := fun _ => Nat → PendingSearch State Action Reading → PendingSearch State Action Reading)
    (fun _ queue => queue)
    (fun left tail remaining index queue =>
      remaining index.succ (seedSearchAfter sameState left index tail index.succ queue))
    states offset pending

private def seedSearch {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (starts : List State) :
    PendingSearch State Action Reading :=
  seedSearchFrom sameState starts Nat.zero ⟨List.nil, List.nil, List.nil⟩

private def extendSearchNode {State : Type u} {Action : Type v} {Reading : Type w}
    (node : SearchNode State Action Reading) (action : Action)
    (leftNext rightNext : PProd State Reading) : SearchNode State Action Reading :=
  ⟨⟨leftNext.fst, rightNext.fst⟩, node.leftStart, node.rightStart,
    List.cons ⟨action, leftNext.snd⟩ node.reversedArchive⟩

private def searchNodeWitness {State : Type u} {Action : Type v} {Reading : Type w}
    (node : SearchNode State Action Reading) : ArchiveMismatch Action Reading :=
  ⟨node.leftStart, node.rightStart, reverseOnto node.reversedArchive List.nil⟩

private def scanNodeActions {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (sameReading : Reading → Reading → Bool)
    (sameCost : Int → Int → Bool) (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (actions : List Action)
    (node : SearchNode State Action Reading) (pending : PendingSearch State Action Reading) :
    Sum (ArchiveMismatch Action Reading) (PendingSearch State Action Reading) :=
  List.rec (motive := fun _ => PendingSearch State Action Reading →
      Sum (ArchiveMismatch Action Reading) (PendingSearch State Action Reading))
    Sum.inr
    (fun action _ remaining queue =>
      Option.casesOn (step node.states.fst action) (remaining queue) (fun leftNext =>
        Option.casesOn (step node.states.snd action) (remaining queue) (fun rightNext =>
          Bool.rec (motive := fun _ => Sum (ArchiveMismatch Action Reading)
              (PendingSearch State Action Reading))
            (remaining queue)
            (let successor := extendSearchNode node action leftNext rightNext
             Bool.rec (motive := fun _ => Sum (ArchiveMismatch Action Reading)
                 (PendingSearch State Action Reading))
               (Sum.inl (searchNodeWitness successor))
               (remaining (enqueueSearchNode sameState successor queue))
               (sameCost (cost node.states.fst action) (cost node.states.snd action)))
            (sameReading leftNext.snd rightNext.snd))))
    actions pending

private def scanNext {State : Type u} {Action : Type v} {Reading : Type w}
    (scan : SearchNode State Action Reading → PendingSearch State Action Reading →
      Sum (ArchiveMismatch Action Reading) (PendingSearch State Action Reading))
    (later : PendingSearch State Action Reading → ArchiveSearchResult Action Reading)
    (picked : Option (PProd (SearchNode State Action Reading) (PendingSearch State Action Reading))) :
    ArchiveSearchResult Action Reading :=
  Option.casesOn (motive := fun _ => ArchiveSearchResult Action Reading)
    picked ArchiveSearchResult.exhausted (fun pair =>
      Sum.casesOn (motive := fun _ => ArchiveSearchResult Action Reading)
        (scan pair.fst pair.snd) ArchiveSearchResult.mismatch later)

private def runArchiveSearch {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (sameReading : Reading → Reading → Bool)
    (sameCost : Int → Int → Bool) (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (actions : List Action)
    (fuel : Nat) (initial : PendingSearch State Action Reading) : ArchiveSearchResult Action Reading :=
  Nat.rec (motive := fun _ => PendingSearch State Action Reading → ArchiveSearchResult Action Reading)
    (fun pending => Option.casesOn (popSearchNode pending) ArchiveSearchResult.exhausted
      (fun _ => ArchiveSearchResult.fuelExhausted))
    (fun _ later pending => scanNext (scanNodeActions sameState sameReading sameCost step cost actions)
      later (popSearchNode pending))
    fuel initial

/-- Scan at most `fuel` queued pairs, preserving the original zero-based start
    indices. The comparators must reflect equality. The supplied action list
    determines which transitions are searched. A fully drained queue and a
    remaining queue are distinct. -/
def searchArchiveClock {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (sameReading : Reading → Reading → Bool)
    (sameCost : Int → Int → Bool) (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (actions : List Action) (starts : List State)
    (fuel : Nat) : ArchiveSearchResult Action Reading :=
  runArchiveSearch sameState sameReading sameCost step cost actions fuel (seedSearch sameState starts)


private theorem reverseOnto_append {A : Type u} (xs ys zs : List A) :
    Eq (reverseOnto xs (ys.append zs)) ((reverseOnto xs ys).append zs) :=
  List.rec (motive := fun entries => ∀ (tail : List A),
      Eq (reverseOnto entries (tail.append zs)) ((reverseOnto entries tail).append zs))
    (fun _ => rfl)
    (fun head _ ih tail => ih (List.cons head tail)) xs ys

private theorem extendedNodeArchive {State : Type u} {Action : Type v} {Reading : Type w}
    (node : SearchNode State Action Reading) (action : Action)
    (leftNext rightNext : PProd State Reading) :
    Eq (searchNodeWitness (extendSearchNode node action leftNext rightNext)).archive
      ((searchNodeWitness node).archive.append (List.cons ⟨action, leftNext.snd⟩ List.nil)) :=
  reverseOnto_append node.reversedArchive List.nil (List.cons ⟨action, leftNext.snd⟩ List.nil)

private theorem extendedNodePaths {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (node : SearchNode State Action Reading) (x y : State) (total : Int) (action : Action)
    (leftNext rightNext : PProd State Reading)
    (leftPath : archiveEnds step cost (searchNodeWitness node).archive x node.states.fst total)
    (rightPath : archiveEnds step cost (searchNodeWitness node).archive y node.states.snd total)
    (leftStep : Eq (step node.states.fst action) (Option.some leftNext))
    (rightStep : Eq (step node.states.snd action) (Option.some rightNext))
    (readingsAgree : Eq leftNext.snd rightNext.snd) :
    let longer := (searchNodeWitness (extendSearchNode node action leftNext rightNext)).archive
    And (archiveEnds step cost longer x leftNext.fst (total.add (cost node.states.fst action)))
      (archiveEnds step cost longer y rightNext.fst (total.add (cost node.states.snd action))) :=
  let earlier := (searchNodeWitness node).archive
  let edge : List (PProd Action Reading) := List.cons ⟨action, leftNext.snd⟩ List.nil
  have rightStepWithReading : Eq (step node.states.snd action)
      (Option.some ⟨rightNext.fst, leftNext.snd⟩) :=
    Eq.subst (motive := fun reading => Eq (step node.states.snd action)
      (Option.some ⟨rightNext.fst, reading⟩)) readingsAgree.symm rightStep
  have left := archiveEnds_append step cost earlier edge x node.states.fst leftNext.fst total
    (cost node.states.fst action) leftPath
    (archiveEnds_single step cost node.states.fst leftNext.fst action leftNext.snd leftStep)
  have right := archiveEnds_append step cost earlier edge y node.states.snd rightNext.fst total
    (cost node.states.snd action) rightPath
    (archiveEnds_single step cost node.states.snd rightNext.fst action leftNext.snd rightStepWithReading)
  Eq.subst (motive := fun path =>
    And (archiveEnds step cost path x leftNext.fst (total.add (cost node.states.fst action)))
      (archiveEnds step cost path y rightNext.fst (total.add (cost node.states.snd action))))
    (extendedNodeArchive node action leftNext rightNext).symm (And.intro left right)



/-- Look up an original start state by its zero-based position. -/
def archiveStartAt {A : Type u} (starts : List A) (index : Nat) : Option A :=
  List.rec (motive := fun _ => Nat → Option A)
    (fun _ => Option.none)
    (fun head _ lookup offset =>
      Nat.rec (motive := fun _ => Option A) (Option.some head) (fun prior _ => lookup prior) offset) starts index

/-- A reported archive replays from its original start indices with unequal costs. -/
def archiveMismatchReplays {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (starts : List State)
    (witness : ArchiveMismatch Action Reading) : Prop :=
  Exists (fun x : State => Exists (fun y : State => Exists (fun left : Int => Exists (fun right : Int =>
    And (Eq (archiveStartAt starts witness.leftStart) (Option.some x))
      (And (Eq (archiveStartAt starts witness.rightStart) (Option.some y))
        (And (Eq (replayArchiveClock step cost sameReading witness.archive x) (Option.some left))
          (And (Eq (replayArchiveClock step cost sameReading witness.archive y) (Option.some right))
            (Not (Eq left right)))))))))

private def validSearchNode {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (starts : List State) (node : SearchNode State Action Reading) : Prop :=
  Exists (fun x : State => Exists (fun y : State => Exists (fun total : Int =>
    And (Eq (archiveStartAt starts node.leftStart) (Option.some x))
      (And (Eq (archiveStartAt starts node.rightStart) (Option.some y))
        (And (archiveEnds step cost (searchNodeWitness node).archive x node.states.fst total)
          (archiveEnds step cost (searchNodeWitness node).archive y node.states.snd total))))))

private theorem extendValidSearchNode {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (starts : List State) (node : SearchNode State Action Reading) (action : Action)
    (leftNext rightNext : PProd State Reading) (valid : validSearchNode step cost starts node)
    (leftStep : Eq (step node.states.fst action) (Option.some leftNext))
    (rightStep : Eq (step node.states.snd action) (Option.some rightNext))
    (readingsAgree : Eq leftNext.snd rightNext.snd)
    (costsAgree : Eq (cost node.states.fst action) (cost node.states.snd action)) :
    validSearchNode step cost starts (extendSearchNode node action leftNext rightNext) :=
  valid.elim (fun x hx => hx.elim (fun y hy => hy.elim (fun total reached =>
    let next := extendSearchNode node action leftNext rightNext
    have paths := extendedNodePaths step cost node x y total action leftNext rightNext
      reached.right.right.left reached.right.right.right leftStep rightStep readingsAgree
    have rightPath := Eq.subst (motive := fun t => archiveEnds step cost (searchNodeWitness next).archive
        y rightNext.fst (total.add t)) costsAgree.symm paths.right
    Exists.intro x (Exists.intro y (Exists.intro (total.add (cost node.states.fst action))
      (And.intro reached.left (And.intro reached.right.left (And.intro paths.left rightPath))))))))

private theorem extendSearchNodeMismatch {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ p q, Iff (Eq (sameReading p q) Bool.true) (Eq p q))
    (starts : List State) (node : SearchNode State Action Reading) (action : Action)
    (leftNext rightNext : PProd State Reading) (valid : validSearchNode step cost starts node)
    (leftStep : Eq (step node.states.fst action) (Option.some leftNext))
    (rightStep : Eq (step node.states.snd action) (Option.some rightNext))
    (readingsAgree : Eq leftNext.snd rightNext.snd)
    (costsDiffer : Not (Eq (cost node.states.fst action) (cost node.states.snd action))) :
    archiveMismatchReplays step cost sameReading starts
      (searchNodeWitness (extendSearchNode node action leftNext rightNext)) :=
  valid.elim (fun x hx => hx.elim (fun y hy => hy.elim (fun total reached =>
    let witness := searchNodeWitness (extendSearchNode node action leftNext rightNext)
    let leftTotal := total.add (cost node.states.fst action)
    let rightTotal := total.add (cost node.states.snd action)
    have paths := extendedNodePaths step cost node x y total action leftNext rightNext
      reached.right.right.left reached.right.right.right leftStep rightStep readingsAgree
    have leftReplay := (replayArchiveClock_correct_iff step cost sameReading readingSound
      witness.archive x leftTotal).mpr
        (archiveEnds_to_archiveHasClock step cost witness.archive x leftNext.fst leftTotal paths.left)
    have rightReplay := (replayArchiveClock_correct_iff step cost sameReading readingSound
      witness.archive y rightTotal).mpr
        (archiveEnds_to_archiveHasClock step cost witness.archive y rightNext.fst rightTotal paths.right)
    Exists.intro x (Exists.intro y (Exists.intro leftTotal (Exists.intro rightTotal
      (And.intro reached.left (And.intro reached.right.left
        (And.intro leftReplay (And.intro rightReplay (fun eq => costsDiffer (Int.add_left_cancel eq))))))))))))



private def allSearchNodes {A : Type u} (P : A → Prop) (xs : List A) : Prop :=
  List.rec (motive := fun _ => Prop) True
    (fun head _ rest => And (P head) rest) xs

private def validPendingSearch {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (starts : List State) (pending : PendingSearch State Action Reading) : Prop :=
  And (allSearchNodes (validSearchNode step cost starts) pending.front)
    (allSearchNodes (validSearchNode step cost starts) pending.back)

private theorem enqueuePreservesValidity {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (starts : List State) (node : SearchNode State Action Reading)
    (pending : PendingSearch State Action Reading) (nodeValid : validSearchNode step cost starts node)
    (pendingValid : validPendingSearch step cost starts pending) :
    validPendingSearch step cost starts (enqueueSearchNode sameState node pending) :=
  let added : PendingSearch State Action Reading :=
    ⟨pending.front, List.cons node pending.back, List.cons node.states pending.visited⟩
  have addedValid : validPendingSearch step cost starts added :=
    And.intro pendingValid.left (And.intro nodeValid pendingValid.right)
  Bool.rec
    (motive := fun duplicate =>
      validPendingSearch step cost starts (Bool.rec (motive := fun _ => PendingSearch State Action Reading)
        added pending duplicate))
    addedValid pendingValid
    (Bool.or (sameState node.states.fst node.states.snd)
      (visitedPair sameState node.states.fst node.states.snd pending.visited))

private theorem checkBool {P : Bool → Prop} (b : Bool)
    (ifFalse : Eq b Bool.false → P Bool.false) (ifTrue : Eq b Bool.true → P Bool.true) : P b :=
  (Bool.rec (motive := fun known => Eq b known → P known) ifFalse ifTrue b) rfl

private theorem checkOption {A : Type u} {P : Option A → Prop} (value : Option A)
    (ifNone : P Option.none) (ifSome : ∀ x, Eq value (Option.some x) → P (Option.some x)) :
    P value :=
  (Option.casesOn (motive := fun known => Eq value known → P known)
    value (fun _ => ifNone) ifSome) rfl

private theorem falseDoesNotEqualTrue (h : Eq Bool.false Bool.true) : False :=
  Eq.subst (motive := fun b => Bool.rec (motive := fun _ => Prop) True False b) h True.intro

private theorem scanActionsPreserveValidity {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ p q, Iff (Eq (sameReading p q) Bool.true) (Eq p q))
    (sameCost : Int → Int → Bool)
    (costSound : ∀ p q, Iff (Eq (sameCost p q) Bool.true) (Eq p q))
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (starts : List State) (actions : List Action) (node : SearchNode State Action Reading)
    (nodeValid : validSearchNode step cost starts node)
    (pending : PendingSearch State Action Reading)
    (pendingValid : validPendingSearch step cost starts pending) :
    Sum.casesOn (motive := fun _ => Prop)
      (scanNodeActions sameState sameReading sameCost step cost actions node pending)
      (archiveMismatchReplays step cost sameReading starts) (validPendingSearch step cost starts) :=
  let ScanResult := Sum (ArchiveMismatch Action Reading) (PendingSearch State Action Reading)
  let valid := fun (result : ScanResult) =>
    Sum.casesOn (motive := fun _ => Prop) result
      (archiveMismatchReplays step cost sameReading starts) (validPendingSearch step cost starts)
  let scan := fun acts => scanNodeActions sameState sameReading sameCost step cost acts node
  List.rec (motive := fun acts => ∀ queue, validPendingSearch step cost starts queue →
      valid (scan acts queue))
    (fun _ evidence => evidence)
    (fun action tail ih queue evidence =>
      let leftStep := step node.states.fst action
      let rightStep := step node.states.snd action
      let remaining := scan tail
      let fallback := remaining queue
      let onPair := fun (l r : PProd State Reading) =>
        let successor := extendSearchNode node action l r
        Bool.rec (motive := fun _ => ScanResult) fallback
          (Bool.rec (motive := fun _ => ScanResult) (Sum.inl (searchNodeWitness successor))
            (remaining (enqueueSearchNode sameState successor queue))
            (sameCost (cost node.states.fst action) (cost node.states.snd action)))
          (sameReading l.snd r.snd)
      let onLeft := fun (l : PProd State Reading) =>
        Option.casesOn (motive := fun _ => ScanResult) rightStep fallback (onPair l)
      have fallbackValid := ih queue evidence
      checkOption (P := fun result => valid (Option.casesOn (motive := fun _ => ScanResult) result fallback onLeft))
        leftStep fallbackValid (fun l hl =>
          checkOption (P := fun result => valid (Option.casesOn (motive := fun _ => ScanResult) result fallback (onPair l)))
            rightStep fallbackValid (fun r hr =>
              let successor := extendSearchNode node action l r
              let witness := searchNodeWitness successor
              let extended := remaining (enqueueSearchNode sameState successor queue)
              checkBool (P := fun equal => valid (Bool.rec (motive := fun _ => ScanResult) fallback
                (Bool.rec (motive := fun _ => ScanResult) (Sum.inl witness) extended
                  (sameCost (cost node.states.fst action) (cost node.states.snd action))) equal))
                (sameReading l.snd r.snd) (fun _ => fallbackValid) (fun readChecked =>
                  have readingsAgree := (readingSound l.snd r.snd).mp readChecked
                  let costL := cost node.states.fst action
                  let costR := cost node.states.snd action
                  checkBool (P := fun equal => valid (Bool.rec (motive := fun _ => ScanResult)
                    (Sum.inl witness) extended equal)) (sameCost costL costR)
                    (fun costChecked =>
                      have unequal : Not (Eq costL costR) := fun h =>
                        falseDoesNotEqualTrue (costChecked.symm.trans ((costSound costL costR).mpr h))
                      extendSearchNodeMismatch step cost sameReading readingSound starts node action l r
                        nodeValid hl hr readingsAgree unequal)
                    (fun costChecked =>
                      have successorValid := extendValidSearchNode step cost starts node action l r nodeValid
                        hl hr readingsAgree ((costSound costL costR).mp costChecked)
                      ih (enqueueSearchNode sameState successor queue)
                        (enqueuePreservesValidity sameState step cost starts successor queue
                          successorValid evidence))))))
    actions pending pendingValid



private theorem reverseOntoValid {A : Type u} (P : A → Prop) (xs tail : List A)
    (validXs : allSearchNodes P xs) (validTail : allSearchNodes P tail) :
    allSearchNodes P (reverseOnto xs tail) :=
  List.rec (motive := fun entries => ∀ (suffix : List A),
      allSearchNodes P entries → allSearchNodes P suffix →
      allSearchNodes P (reverseOnto entries suffix))
    (fun _ _ evidence => evidence)
    (fun head _ ih suffix entriesValid suffixValid =>
      ih (List.cons head suffix) entriesValid.right (And.intro entriesValid.left suffixValid))
    xs tail validXs validTail

private theorem popSearchNodeValid {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (starts : List State) (pending : PendingSearch State Action Reading)
    (pendingValid : validPendingSearch step cost starts pending) :
    Option.casesOn (motive := fun _ => Prop) (popSearchNode pending) True
      (fun picked => And (validSearchNode step cost starts picked.fst)
        (validPendingSearch step cost starts picked.snd)) :=
  let nodeValid := validSearchNode step cost starts
  let reversed := reverseOnto pending.back List.nil
  have reversedValid : allSearchNodes nodeValid reversed :=
    reverseOntoValid nodeValid pending.back List.nil pendingValid.right True.intro
  let resultValid := fun (result : Option (PProd (SearchNode State Action Reading)
        (PendingSearch State Action Reading))) =>
    Option.casesOn (motive := fun _ => Prop) result True
      (fun picked => And (nodeValid picked.fst) (validPendingSearch step cost starts picked.snd))
  let Popped := Option (PProd (SearchNode State Action Reading) (PendingSearch State Action Reading))
  let fromReversed := fun (nodes : List (SearchNode State Action Reading)) =>
    List.casesOn (motive := fun _ => Popped) nodes Option.none
      (fun head rest => Option.some ⟨head, {pending with front := rest, back := List.nil}⟩)
  have reversedResultValid : resultValid (fromReversed reversed) :=
    (List.casesOn (motive := fun nodes => allSearchNodes nodeValid nodes →
        resultValid (fromReversed nodes)) reversed (fun _ => True.intro)
      (fun _ _ evidence =>
        And.intro evidence.left (And.intro evidence.right True.intro))) reversedValid
  let fromFront := fun (nodes : List (SearchNode State Action Reading)) =>
    List.casesOn (motive := fun _ => Popped) nodes (fromReversed reversed)
      (fun head rest => Option.some ⟨head, {pending with front := rest}⟩)
  (List.casesOn (motive := fun nodes => allSearchNodes nodeValid nodes →
      resultValid (fromFront nodes)) pending.front (fun _ => reversedResultValid)
    (fun _ _ evidence =>
      And.intro evidence.left (And.intro evidence.right pendingValid.right))) pendingValid.left



private def startsAtIndices {State : Type u} (lookup : Nat → Option State)
    (states : List State) (offset : Nat) : Prop :=
  List.rec (motive := fun _ => Nat → Prop) (fun _ => True)
    (fun head _ rest index => And (Eq (lookup index) (Option.some head)) (rest index.succ))
    states offset

private theorem shiftStartsAtIndices {State : Type u} (lookup : Nat → Option State)
    (states : List State) (offset : Nat)
    (found : startsAtIndices (fun n => lookup n.succ) states offset) :
    startsAtIndices lookup states offset.succ :=
  List.rec (motive := fun xs => ∀ n,
      startsAtIndices (fun index => lookup index.succ) xs n → startsAtIndices lookup xs n.succ)
    (fun _ evidence => evidence)
    (fun _ _ ih n evidence => And.intro evidence.left (ih n.succ evidence.right))
    states offset found

private theorem allStartsAtIndices {State : Type u} (states : List State) :
    startsAtIndices (archiveStartAt states) states Nat.zero :=
  List.rec (motive := fun xs => startsAtIndices (archiveStartAt xs) xs Nat.zero)
    True.intro
    (fun head tail ih => And.intro rfl
      (shiftStartsAtIndices (archiveStartAt (List.cons head tail)) tail Nat.zero ih)) states

private theorem seedSearchAfterValid {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (starts : List State)
    (left : State) (leftIndex : Nat) (leftAt : Eq (archiveStartAt starts leftIndex) (Option.some left))
    (tail : List State) (rightIndex : Nat) (tailAt : startsAtIndices (archiveStartAt starts) tail rightIndex)
    (pending : PendingSearch State Action Reading)
    (pendingValid : validPendingSearch step cost starts pending) :
    validPendingSearch step cost starts (seedSearchAfter sameState left leftIndex tail rightIndex pending) :=
  List.rec (motive := fun rights => ∀ index, startsAtIndices (archiveStartAt starts) rights index →
    ∀ queue, validPendingSearch step cost starts queue →
      validPendingSearch step cost starts (seedSearchAfter sameState left leftIndex rights index queue))
    (fun _ _ _ evidence => evidence)
    (fun right _ ih index positions queue evidence =>
      let root : SearchNode State Action Reading := ⟨⟨left, right⟩, leftIndex, index, List.nil⟩
      have rootValid : validSearchNode step cost starts root :=
        Exists.intro left (Exists.intro right (Exists.intro Int.zero
          (And.intro leftAt (And.intro positions.left
            (And.intro (And.intro rfl rfl) (And.intro rfl rfl))))))
      ih index.succ positions.right (enqueueSearchNode sameState root queue)
        (enqueuePreservesValidity sameState step cost starts root queue rootValid evidence))
    tail rightIndex tailAt pending pendingValid

private theorem seedSearchValid {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (starts : List State) :
    validPendingSearch step cost starts (seedSearch sameState starts) :=
  List.rec (motive := fun states => ∀ i, startsAtIndices (archiveStartAt starts) states i →
      ∀ pending, validPendingSearch step cost starts pending →
        validPendingSearch step cost starts (seedSearchFrom sameState states i pending))
    (fun _ _ _ evidence => evidence)
    (fun left tail ih index positions queue evidence =>
      ih index.succ positions.right (seedSearchAfter sameState left index tail index.succ queue)
        (seedSearchAfterValid sameState step cost starts left index positions.left tail index.succ
          positions.right queue evidence))
    starts Nat.zero (allStartsAtIndices starts) ⟨List.nil, List.nil, List.nil⟩
    (And.intro True.intro True.intro)



/-- Any reported mismatch can be replayed from its two original start positions.
    This holds even if the search stops before it has processed every pair. -/
theorem searchArchiveClock_sound {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ p q, Iff (Eq (sameReading p q) Bool.true) (Eq p q))
    (sameCost : Int → Int → Bool)
    (costSound : ∀ p q, Iff (Eq (sameCost p q) Bool.true) (Eq p q))
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (starts : List State) (fuel : Nat)
    (witness : ArchiveMismatch Action Reading)
    (found : Eq (searchArchiveClock sameState sameReading sameCost step cost actions starts fuel)
      (ArchiveSearchResult.mismatch witness)) :
    archiveMismatchReplays step cost sameReading starts witness :=
  let Queue := PendingSearch State Action Reading
  let Popped := Option (PProd (SearchNode State Action Reading) Queue)
  let Result := ArchiveSearchResult Action Reading
  let scan := scanNodeActions sameState sameReading sameCost step cost actions
  let ValidResult := fun (res : Result) => ArchiveSearchResult.rec (motive := fun _ => Prop)
    True (archiveMismatchReplays step cost sameReading starts) True res
  let run := runArchiveSearch sameState sameReading sameCost step cost actions
  have validRun : ∀ n (pending : Queue), validPendingSearch step cost starts pending →
      ValidResult (run n pending) :=
    Nat.rec (motive := fun n => ∀ pending : Queue, validPendingSearch step cost starts pending →
        ValidResult (run n pending))
      (fun pending _ => Option.casesOn
        (motive := fun n : Popped => ValidResult
          (Option.casesOn (motive := fun _ => Result) n ArchiveSearchResult.exhausted
            (fun _ => ArchiveSearchResult.fuelExhausted)))
        (popSearchNode pending) True.intro (fun _ => True.intro))
      (fun n ih pending queueValid =>
        let goodPop := fun (picked : Popped) => Option.casesOn (motive := fun _ => Prop)
          picked True (fun pair => And (validSearchNode step cost starts pair.fst)
            (validPendingSearch step cost starts pair.snd))
        checkOption (P := fun picked => ValidResult (scanNext scan (run n) picked))
          (popSearchNode pending) True.intro (fun picked got =>
            have both := Eq.subst (motive := goodPop) got
              (popSearchNodeValid step cost starts pending queueValid)
            let InputValid := fun scanResult => Sum.casesOn (motive := fun _ => Prop)
              scanResult (archiveMismatchReplays step cost sameReading starts)
              (validPendingSearch step cost starts)
            let returnOrContinue := fun scanResult =>
              Sum.casesOn (motive := fun _ => Result) scanResult ArchiveSearchResult.mismatch (run n)
            have scanned := scanActionsPreserveValidity sameState sameReading readingSound sameCost
              costSound step cost starts actions picked.fst both.left picked.snd both.right
            (Sum.casesOn (motive := fun result => InputValid result →
                  ValidResult (returnOrContinue result)) (scan picked.fst picked.snd)
              (fun _ replays => replays) (fun pendingAfter actionsValid => ih pendingAfter actionsValid))
              scanned))
  have beforeReturning := validRun fuel (seedSearch sameState starts) (seedSearchValid sameState step cost starts)
  Eq.subst (motive := ValidResult) found beforeReturning


end Omega.Computability
