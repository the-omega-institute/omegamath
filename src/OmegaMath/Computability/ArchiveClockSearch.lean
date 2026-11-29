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

private def skipsSearchNode {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (node : SearchNode State Action Reading)
    (pending : PendingSearch State Action Reading) : Bool :=
  Bool.or (sameState node.states.fst node.states.snd)
    (visitedPair sameState node.states.fst node.states.snd pending.visited)

private def enqueueSearchNode {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (node : SearchNode State Action Reading)
    (pending : PendingSearch State Action Reading) : PendingSearch State Action Reading :=
  Bool.rec (motive := fun _ => PendingSearch State Action Reading)
    { pending with
      back := List.cons node pending.back
      visited := List.cons ⟨node.states.fst, node.states.snd⟩ pending.visited }
    pending
    (skipsSearchNode sameState node pending)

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

private theorem appendAssociative {A : Type u} (xs ys zs : List A) :
    Eq ((xs.append ys).append zs) (xs.append (ys.append zs)) :=
  List.rec (motive := fun left => Eq ((left.append ys).append zs) (left.append (ys.append zs)))
    rfl (fun head _ ih => congrArg (List.cons head) ih) xs

private theorem appendEmpty {A : Type u} (xs : List A) : Eq (xs.append List.nil) xs :=
  List.rec (motive := fun list => Eq (list.append List.nil) list)
    rfl (fun head _ ih => congrArg (List.cons head) ih) xs

private def queuedNodes {State : Type u} {Action : Type v} {Reading : Type w}
    (pending : PendingSearch State Action Reading) : List (SearchNode State Action Reading) :=
  pending.front.append (reverseOnto pending.back List.nil)

private theorem queuedNodes_enqueue {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (node : SearchNode State Action Reading)
    (pending : PendingSearch State Action Reading) :
    Eq (queuedNodes (enqueueSearchNode sameState node pending))
      (Bool.rec (motive := fun _ => List (SearchNode State Action Reading))
        ((queuedNodes pending).append (List.cons node List.nil)) (queuedNodes pending)
        (skipsSearchNode sameState node pending)) :=
  let Nodes := List (SearchNode State Action Reading)
  let extension := List.cons node List.nil
  let added : PendingSearch State Action Reading :=
    ⟨pending.front, List.cons node pending.back, List.cons node.states pending.visited⟩
  Bool.rec (motive := fun skip =>
    Eq (queuedNodes (Bool.rec (motive := fun _ => PendingSearch State Action Reading) added pending skip))
      (Bool.rec (motive := fun _ => Nodes) ((queuedNodes pending).append extension) (queuedNodes pending) skip))
    ((congrArg (List.append pending.front) (reverseOnto_append pending.back List.nil extension)).trans
      (appendAssociative pending.front (reverseOnto pending.back List.nil) extension).symm)
    rfl (skipsSearchNode sameState node pending)

private theorem queuedNodes_pop {State : Type u} {Action : Type v} {Reading : Type w}
    (pending : PendingSearch State Action Reading) :
    Eq (Option.map (fun pair => PProd.mk pair.fst (queuedNodes pair.snd)) (popSearchNode pending))
      (List.casesOn (queuedNodes pending) Option.none (fun node rest => Option.some ⟨node, rest⟩)) :=
  let Node := SearchNode State Action Reading
  let Queue := PendingSearch State Action Reading
  let Pop := Option (PProd Node Queue)
  let Head := Option (PProd Node (List Node))
  let toNodes : Pop → Head := Option.map (fun pair => PProd.mk pair.fst (queuedNodes pair.snd))
  let takeHead := fun (nodes : List Node) => List.casesOn (motive := fun _ => Head)
    nodes Option.none (fun node rest => Option.some (PProd.mk node rest))
  let statement := fun (queue : Queue) => Eq (toNodes (popSearchNode queue)) (takeHead (queuedNodes queue))
  PendingSearch.rec (motive := statement) (fun front back visited =>
    List.casesOn (motive := fun nodes => statement ⟨nodes, back, visited⟩) front
      (List.casesOn (motive := fun nodes => Eq (toNodes (List.casesOn (motive := fun _ => Pop)
          nodes Option.none (fun node rest => Option.some ⟨node, ⟨rest, List.nil, visited⟩⟩)))
          (takeHead nodes)) (reverseOnto back List.nil) rfl
        (fun node rest => congrArg (fun queue => Option.some (PProd.mk node queue)) (appendEmpty rest)))
      (fun _ _ => rfl)) pending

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
    (skipsSearchNode sameState node pending)

private theorem checkBool {P : Bool → Prop} (b : Bool)
    (ifFalse : Eq b Bool.false → P Bool.false) (ifTrue : Eq b Bool.true → P Bool.true) : P b :=
  (Bool.rec (motive := fun known => Eq b known → P known) ifFalse ifTrue b) rfl

private theorem checkOption {A : Type u} {P : Option A → Prop} (value : Option A)
    (ifNone : P Option.none) (ifSome : ∀ x, Eq value (Option.some x) → P (Option.some x)) :
    P value :=
  (Option.casesOn (motive := fun known => Eq value known → P known)
    value (fun _ => ifNone) ifSome) rfl

private def nodeDepth {State : Type u} {Action : Type v} {Reading : Type w}
    (node : SearchNode State Action Reading) : Nat :=
  (searchNodeWitness node).archive.length

private theorem extendNodeDepth {State : Type u} {Action : Type v} {Reading : Type w}
    (node : SearchNode State Action Reading) (action : Action)
    (leftNext rightNext : PProd State Reading) :
    Eq (nodeDepth (extendSearchNode node action leftNext rightNext)) (nodeDepth node).succ :=
  let archive := (searchNodeWitness node).archive
  let edge : PProd Action Reading := ⟨action, leftNext.snd⟩
  have extra : Eq (List.length (archive.append (List.cons edge List.nil))) archive.length.succ :=
    List.rec (motive := fun path => Eq (List.length (path.append (List.cons edge List.nil))) path.length.succ)
      rfl (fun _ _ ih => congrArg Nat.succ ih) archive
  (congrArg List.length (extendedNodeArchive node action leftNext rightNext)).trans extra

/-- Depths are nondecreasing between the two inclusive bounds. -/
private def orderedDepths {State : Type u} {Action : Type v} {Reading : Type w}
    (lower upper : Nat) (nodes : List (SearchNode State Action Reading)) : Prop :=
  List.rec (motive := fun _ => Nat → Prop) (fun before => Nat.le before upper)
    (fun node _ remaining before => And (Nat.le before (nodeDepth node)) (remaining (nodeDepth node)))
    nodes lower

private theorem widenDepthBound {State : Type u} {Action : Type v} {Reading : Type w}
    (lower upper extra : Nat) (nodes : List (SearchNode State Action Reading))
    (grows : Nat.le upper extra) (ordered : orderedDepths lower upper nodes) :
    orderedDepths lower extra nodes :=
  List.rec (motive := fun entries => ∀ lo, orderedDepths lo upper entries → orderedDepths lo extra entries)
    (fun _ bound => Nat.le_trans bound grows)
    (fun node _ ih _ bound => And.intro bound.left (ih (nodeDepth node) bound.right))
    nodes lower ordered

private theorem enqueueAtDepthBound {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (node : SearchNode State Action Reading)
    (pending : PendingSearch State Action Reading) (lower upper : Nat)
    (atBound : Eq (nodeDepth node) upper) (ordered : orderedDepths lower upper (queuedNodes pending)) :
    orderedDepths lower upper (queuedNodes (enqueueSearchNode sameState node pending)) :=
  let Add := fun (nodes : List (SearchNode State Action Reading)) => List.append nodes (List.cons node List.nil)
  have appendAtBound : ∀ lo nodes, orderedDepths lo upper nodes → orderedDepths lo upper (Add nodes) :=
    fun lo nodes => List.rec
      (motive := fun entries => ∀ floor, orderedDepths floor upper entries → orderedDepths floor upper (Add entries))
      (fun floor bound => And.intro
        (Eq.subst (motive := fun n => Nat.le floor n) atBound.symm bound)
        (Eq.subst (motive := fun n => Nat.le n upper) atBound.symm (Nat.le_refl upper)))
      (fun entry _ ih _ bound => And.intro bound.left (ih (nodeDepth entry) bound.right))
      nodes lo
  have next := Bool.rec (motive := fun skip => orderedDepths lower upper
      (Bool.rec (motive := fun _ => List (SearchNode State Action Reading))
        (Add (queuedNodes pending)) (queuedNodes pending) skip))
    (appendAtBound lower (queuedNodes pending) ordered) ordered (skipsSearchNode sameState node pending)
  Eq.subst (motive := orderedDepths lower upper) (queuedNodes_enqueue sameState node pending).symm next

private theorem scanPreservesDepths {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (sameReading : Reading → Reading → Bool)
    (sameCost : Int → Int → Bool) (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (actions : List Action) (node : SearchNode State Action Reading)
    (pending : PendingSearch State Action Reading)
    (ordered : orderedDepths (nodeDepth node) (nodeDepth node).succ (queuedNodes pending)) :
    Sum.casesOn (motive := fun _ => Prop) (scanNodeActions sameState sameReading sameCost step cost actions node pending)
      (fun witness => Eq witness.archive.length (nodeDepth node).succ)
      (fun rest => orderedDepths (nodeDepth node) (nodeDepth node).succ (queuedNodes rest)) :=
  let Queue := PendingSearch State Action Reading
  let Scan := Sum (ArchiveMismatch Action Reading) Queue
  let depth := nodeDepth node
  let orderedQueue := fun (queue : Queue) => orderedDepths depth depth.succ (queuedNodes queue)
  let valid := fun (result : Scan) => Sum.casesOn (motive := fun _ => Prop) result
    (fun witness => Eq witness.archive.length depth.succ) orderedQueue
  let scan := fun actions => scanNodeActions sameState sameReading sameCost step cost actions node
  List.rec (motive := fun actions => ∀ queue, orderedQueue queue → valid (scan actions queue))
    (fun _ good => good)
    (fun action rest ih queue good =>
      let fallback := scan rest queue
      let onPair := fun (left right : PProd State Reading) =>
        let child := extendSearchNode node action left right
        Bool.rec (motive := fun _ => Scan) fallback
          (Bool.rec (motive := fun _ => Scan) (Sum.inl (searchNodeWitness child))
            (scan rest (enqueueSearchNode sameState child queue))
            (sameCost (cost node.states.fst action) (cost node.states.snd action)))
          (sameReading left.snd right.snd)
      let onLeft := fun (left : PProd State Reading) => Option.casesOn (motive := fun _ => Scan)
        (step node.states.snd action) fallback (onPair left)
      have skip := ih queue good
      checkOption (P := fun result => valid (Option.casesOn (motive := fun _ => Scan) result fallback onLeft))
        (step node.states.fst action) skip (fun left _ =>
          checkOption (P := fun result => valid
              (Option.casesOn (motive := fun _ => Scan) result fallback (onPair left)))
            (step node.states.snd action) skip (fun right _ =>
              let child := extendSearchNode node action left right
              let updated := enqueueSearchNode sameState child queue
              let compared := sameCost (cost node.states.fst action) (cost node.states.snd action)
              let hit : Scan := Sum.inl (searchNodeWitness child)
              let proceed : Scan := scan rest updated
              have nextDepth := extendNodeDepth node action left right
              let result := Bool.rec (motive := fun _ => Scan) hit proceed compared
              checkBool (P := fun same => valid (Bool.rec (motive := fun _ => Scan) fallback result same))
                (sameReading left.snd right.snd) (fun _ => skip) (fun _ =>
                  checkBool (P := fun same => valid (Bool.rec (motive := fun _ => Scan) hit proceed same))
                    compared (fun _ => nextDepth)
                    (fun _ => ih updated (enqueueAtDepthBound sameState child queue depth depth.succ nextDepth good))))))
    actions pending ordered

private theorem orderedDepthsBound {State : Type u} {Action : Type v} {Reading : Type w}
    (lower upper : Nat) (nodes : List (SearchNode State Action Reading)) :
    orderedDepths lower upper nodes → Nat.le lower upper :=
  List.rec (motive := fun entries => ∀ lo, orderedDepths lo upper entries → Nat.le lo upper)
    (fun _ bound => bound)
    (fun node _ ih _ bound => Nat.le_trans bound.left (ih (nodeDepth node) bound.right))
    nodes lower

private theorem popOrderedDepths {State : Type u} {Action : Type v} {Reading : Type w}
    (pending : PendingSearch State Action Reading) (lower upper : Nat)
    (ordered : orderedDepths lower upper (queuedNodes pending)) :
    Option.casesOn (motive := fun _ => Prop) (popSearchNode pending) True
      (fun picked => And (Nat.le lower (nodeDepth picked.fst))
        (orderedDepths (nodeDepth picked.fst) upper (queuedNodes picked.snd))) :=
  let Node := SearchNode State Action Reading
  let Queue := PendingSearch State Action Reading
  let Head := Option (PProd Node (List Node))
  let Pop := Option (PProd Node Queue)
  let valid := fun (picked : Head) => Option.casesOn (motive := fun _ => Prop) picked True
    (fun pair => And (Nat.le lower (nodeDepth pair.fst)) (orderedDepths (nodeDepth pair.fst) upper pair.snd))
  let toNodes : Pop → Head := Option.map (fun picked => PProd.mk picked.fst (queuedNodes picked.snd))
  let takeHead := fun (nodes : List Node) => List.casesOn (motive := fun _ => Head)
    nodes Option.none (fun head rest => Option.some (PProd.mk head rest))
  have fromList : valid (takeHead (queuedNodes pending)) :=
    (List.casesOn (motive := fun nodes => orderedDepths lower upper nodes → valid (takeHead nodes))
      (queuedNodes pending) (fun _ => True.intro) (fun _ _ evidence => evidence)) ordered
  have mapped : valid (toNodes (popSearchNode pending)) :=
    Eq.subst (motive := valid) (queuedNodes_pop pending).symm fromList
  (Option.casesOn (motive := fun picked : Pop => valid (toNodes picked) →
      Option.casesOn (motive := fun _ => Prop) picked True (fun pair =>
        And (Nat.le lower (nodeDepth pair.fst)) (orderedDepths (nodeDepth pair.fst) upper (queuedNodes pair.snd))))
    (popSearchNode pending) (fun proof => proof) (fun _ proof => proof)) mapped

private theorem seedSearchDepths {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (starts : List State) :
    orderedDepths Nat.zero Nat.zero
      (queuedNodes (seedSearch (Action := Action) (Reading := Reading) sameState starts)) :=
  let Queue := PendingSearch State Action Reading
  let zeroDepth := fun (queue : Queue) => orderedDepths Nat.zero Nat.zero (queuedNodes queue)
  have after : ∀ (left : State) leftIndex tail index (queue : Queue), zeroDepth queue →
      zeroDepth (seedSearchAfter sameState left leftIndex tail index queue) :=
    fun left leftIndex tail =>
      List.rec (motive := fun states => ∀ i (queue : Queue), zeroDepth queue →
          zeroDepth (seedSearchAfter sameState left leftIndex states i queue))
        (fun _ _ evidence => evidence)
        (fun right _ ih index queue evidence =>
          let root : SearchNode State Action Reading := ⟨⟨left, right⟩, leftIndex, index, List.nil⟩
          ih index.succ (enqueueSearchNode sameState root queue)
            (enqueueAtDepthBound sameState root queue Nat.zero Nat.zero rfl evidence))
        tail
  List.rec (motive := fun states => ∀ i (queue : Queue), zeroDepth queue →
      zeroDepth (seedSearchFrom sameState states i queue))
    (fun _ _ evidence => evidence)
    (fun left tail ih index queue evidence =>
      ih index.succ (seedSearchAfter sameState left index tail index.succ queue)
        (after left index tail index.succ queue evidence))
    starts Nat.zero ⟨List.nil, List.nil, List.nil⟩ (Nat.le_refl Nat.zero)

private theorem falseDoesNotEqualTrue (h : Eq Bool.false Bool.true) : False :=
  Eq.subst (motive := fun b => Bool.rec (motive := fun _ => Prop) True False b) h True.intro

private theorem boolAndTrue (left right : Bool) : Iff (Eq (Bool.and left right) Bool.true)
    (And (Eq left Bool.true) (Eq right Bool.true)) :=
  Bool.rec (motive := fun value => Iff (Eq (Bool.and value right) Bool.true)
      (And (Eq value Bool.true) (Eq right Bool.true)))
    (Iff.intro (fun impossible => False.elim (falseDoesNotEqualTrue impossible))
      (fun proof => False.elim (falseDoesNotEqualTrue proof.left)))
    (Iff.intro (fun proof => And.intro rfl proof) (fun proof => proof.right)) left

private theorem boolOrTrue (left right : Bool) : Iff (Eq (Bool.or left right) Bool.true)
    (Or (Eq left Bool.true) (Eq right Bool.true)) :=
  Bool.rec (motive := fun value => Iff (Eq (Bool.or value right) Bool.true)
      (Or (Eq value Bool.true) (Eq right Bool.true)))
    (Iff.intro Or.inr (fun either => either.elim
      (fun no => False.elim (falseDoesNotEqualTrue no)) (fun yes => yes)))
    (Iff.intro (fun _ => Or.inl rfl) (fun _ => rfl)) left

private def sameUnorderedPair {State : Type u} (p q : PProd State State) : Prop :=
  Or (And (Eq p.fst q.fst) (Eq p.snd q.snd)) (And (Eq p.fst q.snd) (Eq p.snd q.fst))

private def containsMatching {A : Type u} (P : A → Prop) (xs : List A) : Prop :=
  List.rec (motive := fun _ => Prop) False (fun head _ rest => Or (P head) rest) xs

private def coversPair {State : Type u} (p : PProd State State) (visited : List (PProd State State)) : Prop :=
  Or (Eq p.fst p.snd) (containsMatching (sameUnorderedPair p) visited)

private theorem visitedPairCorrect {State : Type u} (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (p : PProd State State) (visited : List (PProd State State)) :
    Iff (Eq (visitedPair sameState p.fst p.snd visited) Bool.true)
      (containsMatching (sameUnorderedPair p) visited) :=
  let matchOrientation := fun (x y : State) => Bool.and (sameState p.fst x) (sameState p.snd y)
  have orientation (x y : State) : Iff (Eq (matchOrientation x y) Bool.true)
      (And (Eq p.fst x) (Eq p.snd y)) :=
    let cmp := boolAndTrue (sameState p.fst x) (sameState p.snd y)
    Iff.intro
      (fun proof =>
        let pair := cmp.mp proof
        And.intro ((stateSound p.fst x).mp pair.left) ((stateSound p.snd y).mp pair.right))
      (fun pair => cmp.mpr (And.intro ((stateSound p.fst x).mpr pair.left) ((stateSound p.snd y).mpr pair.right)))
  have pairCorrect (q : PProd State State) :
      Iff (Eq (Bool.or (matchOrientation q.fst q.snd) (matchOrientation q.snd q.fst)) Bool.true)
        (sameUnorderedPair p q) :=
    let either := boolOrTrue (matchOrientation q.fst q.snd) (matchOrientation q.snd q.fst)
    Iff.intro
      (fun proof => (either.mp proof).elim
        (fun straight => Or.inl ((orientation q.fst q.snd).mp straight))
        (fun swapped => Or.inr ((orientation q.snd q.fst).mp swapped)))
      (fun proof => either.mpr (proof.elim
        (fun straight => Or.inl ((orientation q.fst q.snd).mpr straight))
        (fun swapped => Or.inr ((orientation q.snd q.fst).mpr swapped))))
  List.rec (motive := fun candidates =>
      Iff (Eq (visitedPair sameState p.fst p.snd candidates) Bool.true)
        (containsMatching (sameUnorderedPair p) candidates))
    (Iff.intro falseDoesNotEqualTrue (fun no => False.elim no))
    (fun other rest ih =>
      let matchesHead := Bool.or (matchOrientation other.fst other.snd) (matchOrientation other.snd other.fst)
      let either := boolOrTrue matchesHead (visitedPair sameState p.fst p.snd rest)
      Iff.intro
        (fun proof => (either.mp proof).elim (fun atHead => Or.inl ((pairCorrect other).mp atHead))
          (fun inTail => Or.inr (ih.mp inTail)))
        (fun proof => either.mpr (proof.elim (fun atHead => Or.inl ((pairCorrect other).mpr atHead))
          (fun inTail => Or.inr (ih.mpr inTail)))))
    visited

private theorem skipsSearchNodeCorrect {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (node : SearchNode State Action Reading) (pending : PendingSearch State Action Reading) :
    Iff (Eq (skipsSearchNode sameState node pending) Bool.true) (coversPair node.states pending.visited) :=
  let p := node.states
  let either := boolOrTrue (sameState p.fst p.snd) (visitedPair sameState p.fst p.snd pending.visited)
  let diagonal := stateSound p.fst p.snd
  let seen := visitedPairCorrect sameState stateSound p pending.visited
  Iff.intro (fun proof => (either.mp proof).elim (fun same => Or.inl (diagonal.mp same))
      (fun occurs => Or.inr (seen.mp occurs)))
    (fun proof => either.mpr (proof.elim (fun same => Or.inl (diagonal.mpr same))
      (fun occurs => Or.inr (seen.mpr occurs))))

private theorem matchingPairTrans {State : Type u} {a b c : PProd State State}
    (ab : sameUnorderedPair a b) (bc : sameUnorderedPair b c) : sameUnorderedPair a c :=
  ab.elim
    (fun aligned => bc.elim
      (fun same => Or.inl (And.intro (aligned.left.trans same.left) (aligned.right.trans same.right)))
      (fun swap => Or.inr (And.intro (aligned.left.trans swap.left) (aligned.right.trans swap.right))))
    (fun reversed => bc.elim
      (fun same => Or.inr (And.intro (reversed.left.trans same.right) (reversed.right.trans same.left)))
      (fun swap => Or.inl (And.intro (reversed.left.trans swap.right) (reversed.right.trans swap.left))))

private theorem containsMatchingImplies {A : Type u} {P Q : A → Prop}
    (xs : List A) (implies : ∀ x, P x → Q x) :
    containsMatching P xs → containsMatching Q xs :=
  List.rec (motive := fun entries => containsMatching P entries → containsMatching Q entries)
    (fun no => no)
    (fun head _ ih yes => yes.elim (fun atHead => Or.inl (implies head atHead)) (fun tail => Or.inr (ih tail))) xs

private theorem matchingPairCovered {State : Type u} {p q : PProd State State}
    (visited : List (PProd State State)) (samePair : sameUnorderedPair p q)
    (covered : coversPair q visited) : coversPair p visited :=
  covered.elim
    (fun diagonal => Or.inl (samePair.elim
      (fun aligned => aligned.left.trans (diagonal.trans aligned.right.symm))
      (fun reversed => reversed.left.trans (diagonal.symm.trans reversed.right.symm))))
    (fun found => Or.inr (containsMatchingImplies visited
      (fun _ equivalent => matchingPairTrans samePair equivalent) found))

private theorem enqueueCoverage {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (node : SearchNode State Action Reading) (pending : PendingSearch State Action Reading)
    (p : PProd State State) :
    Iff (coversPair p (enqueueSearchNode sameState node pending).visited)
      (Or (coversPair p pending.visited) (sameUnorderedPair p node.states)) :=
  let Queue := PendingSearch State Action Reading
  let added : Queue := ⟨pending.front, List.cons node pending.back, List.cons node.states pending.visited⟩
  let expected := Or (coversPair p pending.visited) (sameUnorderedPair p node.states)
  let whenAdded : Iff (coversPair p added.visited) expected :=
    Iff.intro
      (fun covered => covered.elim (fun same => Or.inl (Or.inl same))
        (fun seen => seen.elim (fun fresh => Or.inr fresh) (fun old => Or.inl (Or.inr old))))
      (fun covered => covered.elim
        (fun old => old.elim Or.inl (fun earlier => Or.inr (Or.inr earlier)))
        (fun fresh => Or.inr (Or.inl fresh)))
  checkBool (P := fun skip => Iff
      (coversPair p (Bool.rec (motive := fun _ => Queue) added pending skip).visited) expected)
    (skipsSearchNode sameState node pending)
    (fun _ => whenAdded)
    (fun skipped =>
      let existing := (skipsSearchNodeCorrect sameState stateSound node pending).mp skipped
      Iff.intro Or.inl
        (fun covered => covered.elim (fun old => old)
          (fun same => matchingPairCovered pending.visited same existing)))

private def preservesCoverage {State : Type u} (before after : List (PProd State State)) : Prop :=
  ∀ p, coversPair p before → coversPair p after

private theorem seedAfterCoverage {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (left : State) (leftIndex : Nat) (tail : List State) (rightIndex : Nat)
    (pending : PendingSearch State Action Reading) :
    let visited := (seedSearchAfter sameState left leftIndex tail rightIndex pending).visited
    And (preservesCoverage pending.visited visited)
      (∀ other, containsMatching (Eq other) tail → coversPair ⟨left, other⟩ visited) :=
  let Queue := PendingSearch State Action Reading
  let valid := fun tail index (queue : Queue) =>
    let visited := (seedSearchAfter sameState left leftIndex tail index queue).visited
    And (preservesCoverage queue.visited visited)
      (∀ other, containsMatching (Eq other) tail → coversPair ⟨left, other⟩ visited)
  List.rec (motive := fun tail => ∀ index (queue : Queue), valid tail index queue)
    (fun _ _ => And.intro (fun _ present => present) (fun _ impossible => False.elim impossible))
    (fun head _ ih index queue =>
      let root : SearchNode State Action Reading := ⟨⟨left, head⟩, leftIndex, index, List.nil⟩
      let extended := enqueueSearchNode sameState root queue
      let afterwards := ih index.succ extended
      let coversRoot := enqueueCoverage sameState stateSound root queue
      And.intro (fun p present => afterwards.left p ((coversRoot p).mpr (Or.inl present)))
        (fun other seen => seen.elim
          (fun atHead => afterwards.left ⟨left, other⟩
            ((coversRoot ⟨left, other⟩).mpr (Or.inr (Or.inl (And.intro rfl atHead)))))
          (fun atTail => afterwards.right other atTail)))
    tail rightIndex pending

private theorem seedFromCoverage {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (starts : List State) (offset : Nat) (pending : PendingSearch State Action Reading) :
    let visited := (seedSearchFrom sameState starts offset pending).visited
    And (preservesCoverage pending.visited visited) (∀ x y,
      containsMatching (Eq x) starts → containsMatching (Eq y) starts → coversPair ⟨x, y⟩ visited) :=
  let Queue := PendingSearch State Action Reading
  let valid := fun starts offset (queue : Queue) =>
    let visited := (seedSearchFrom sameState starts offset queue).visited
    And (preservesCoverage queue.visited visited) (∀ x y,
      containsMatching (Eq x) starts → containsMatching (Eq y) starts → coversPair ⟨x, y⟩ visited)
  List.rec (motive := fun starts => ∀ offset (queue : Queue), valid starts offset queue)
    (fun _ _ => And.intro (fun _ present => present) (fun _ _ no _ => False.elim no))
    (fun head tail ih index queue =>
      let headSeeds := seedSearchAfter sameState head index tail index.succ queue
      let after := seedAfterCoverage sameState stateSound head index tail index.succ queue
      let rest := ih index.succ headSeeds
      let visited := (seedSearchFrom sameState tail index.succ headSeeds).visited
      And.intro (fun p present => rest.left p (after.left p present))
        (fun x y xMember yMember => xMember.elim
          (fun xHead => yMember.elim
            (fun yHead => Or.inl (xHead.trans yHead.symm))
            (fun yTail =>
              matchingPairCovered (p := ⟨x, y⟩) (q := ⟨head, y⟩) visited (Or.inl (And.intro xHead rfl))
                (rest.left ⟨head, y⟩ (after.right y yTail))))
          (fun xTail => yMember.elim
            (fun yHead =>
              matchingPairCovered (p := ⟨x, y⟩) (q := ⟨head, x⟩) visited (Or.inr (And.intro rfl yHead))
                (rest.left ⟨head, x⟩ (after.right x xTail)))
            (fun yTail => rest.right x y xTail yTail))))
    starts offset pending

private theorem lookupYieldsMember {State : Type u} (states : List State) (index : Nat) (state : State)
    (atIndex : Eq (archiveStartAt states index) (Option.some state)) :
    containsMatching (Eq state) states :=
  let result := fun entries index state => Eq (archiveStartAt entries index) (Option.some state)
  List.rec (motive := fun entries => ∀ index state, result entries index state → containsMatching (Eq state) entries)
    (fun _ _ no => Eq.subst (motive := fun (value : Option State) =>
      Option.casesOn (motive := fun _ => Prop) value True (fun _ => False)) no True.intro)
    (fun head tail ih index state =>
      Nat.rec (motive := fun n => result (List.cons head tail) n state →
          containsMatching (Eq state) (List.cons head tail))
        (fun atHead => Or.inl (congrArg (fun (value : Option State) => value.getD head) atHead.symm))
        (fun n _ atTail => Or.inr (ih n state atTail)) index)
    states index state atIndex

private theorem seedSearchCoversIndexedPair {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (starts : List State) (i j : Nat) (x y : State)
    (atI : Eq (archiveStartAt starts i) (Option.some x))
    (atJ : Eq (archiveStartAt starts j) (Option.some y)) :
    coversPair ⟨x, y⟩ (seedSearch (Action := Action) (Reading := Reading) sameState starts).visited :=
  let initial : PendingSearch State Action Reading := ⟨List.nil, List.nil, List.nil⟩
  (seedFromCoverage sameState stateSound starts Nat.zero initial).right x y
    (lookupYieldsMember starts i x atI) (lookupYieldsMember starts j y atJ)

private def scannedActionCovered {State : Type u} {Reading : Type w}
    (left right : Option (PProd State Reading)) (leftCost rightCost : Int)
    (visited : List (PProd State State)) : Prop :=
  Option.casesOn (motive := fun _ => Prop) left True (fun l =>
    Option.casesOn (motive := fun _ => Prop) right True (fun r =>
      Eq l.snd r.snd → And (Eq leftCost rightCost) (coversPair ⟨l.fst, r.fst⟩ visited)))

private theorem scanRowCoverage {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (sameCost : Int → Int → Bool)
    (costSound : ∀ x y, Iff (Eq (sameCost x y) Bool.true) (Eq x y))
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (node : SearchNode State Action Reading) (actions : List Action) (pending : PendingSearch State Action Reading) :
    Sum.casesOn (motive := fun _ => Prop)
      (scanNodeActions sameState sameReading sameCost step cost actions node pending) (fun _ => True)
      (fun next => And (preservesCoverage pending.visited next.visited)
        (allSearchNodes (fun action => scannedActionCovered (step node.states.fst action)
          (step node.states.snd action) (cost node.states.fst action) (cost node.states.snd action) next.visited) actions)) :=
  let Queue := PendingSearch State Action Reading
  let Scan := Sum (ArchiveMismatch Action Reading) Queue
  let read := fun (l r : PProd State Reading) => sameReading l.snd r.snd
  let left := node.states.fst
  let right := node.states.snd
  let checked := fun (q : Queue) (action : Action) => scannedActionCovered (step left action) (step right action)
    (cost left action) (cost right action) q.visited
  let valid := fun actions (queue : Queue) (result : Scan) =>
    Sum.casesOn (motive := fun _ => Prop) result (fun _ => True)
      (fun next => And (preservesCoverage queue.visited next.visited) (allSearchNodes (checked next) actions))
  let scan := fun actions => scanNodeActions sameState sameReading sameCost step cost actions node
  List.rec (motive := fun actions => ∀ queue : Queue, valid actions queue (scan actions queue))
    (fun _ => And.intro (fun _ found => found) True.intro)
    (fun action more ih queue =>
      let leftCost := cost left action
      let rightCost := cost right action
      let leftStep := step left action
      let rightStep := step right action
      let Transition := Option (PProd State Reading)
      let consider := fun (l r : Transition) (result : Scan) =>
        Sum.casesOn (motive := fun _ => Prop) result (fun _ => True)
          (fun next => And (preservesCoverage queue.visited next.visited)
            (And (scannedActionCovered l r leftCost rightCost next.visited) (allSearchNodes (checked next) more)))
      have finishRow (l r : Transition) (current : Queue)
          (includesOld : preservesCoverage queue.visited current.visited)
          (first : ∀ next : Queue, preservesCoverage current.visited next.visited →
            scannedActionCovered l r leftCost rightCost next.visited) :
          consider l r (scan more current) :=
        (Sum.casesOn (motive := fun result => valid more current result → consider l r result)
          (scan more current) (fun _ old => old)
          (fun next old => And.intro (fun p previous => old.left p (includesOld p previous))
            (And.intro (first next old.left) old.right))) (ih current)
      let fallback := scan more queue
      let compared := sameCost leftCost rightCost
      let onPair := fun (l r : PProd State Reading) =>
        let child := extendSearchNode node action l r
        Bool.rec (motive := fun _ => Scan) fallback
          (Bool.rec (motive := fun _ => Scan) (Sum.inl (searchNodeWitness child))
            (scan more (enqueueSearchNode sameState child queue)) compared) (read l r)
      let onLeft := fun (l : PProd State Reading) => Option.casesOn (motive := fun _ => Scan)
        rightStep fallback (onPair l)
      checkOption (P := fun l => consider l rightStep
        (Option.casesOn (motive := fun _ => Scan) l fallback onLeft)) leftStep
        (finishRow Option.none rightStep queue (fun _ found => found) (fun _ _ => True.intro))
        (fun l _ => checkOption (P := fun r => consider (Option.some l) r
          (Option.casesOn (motive := fun _ => Scan) r fallback (onPair l))) rightStep
          (finishRow (Option.some l) Option.none queue (fun _ found => found) (fun _ _ => True.intro))
          (fun r _ =>
            let child := extendSearchNode node action l r
            let enqueued := enqueueSearchNode sameState child queue
            let hit : Scan := Sum.inl (searchNodeWitness child)
            let proceed := scan more enqueued
            let next := Bool.rec (motive := fun _ => Scan) hit proceed compared
            let resultValid := consider (Option.some l) (Option.some r)
            checkBool (P := fun b => resultValid (Bool.rec (motive := fun _ => Scan) fallback next b)) (read l r)
              (fun unequal =>
                finishRow (Option.some l) (Option.some r) queue (fun _ found => found) (fun _ _ equal =>
                  False.elim (falseDoesNotEqualTrue (unequal.symm.trans ((readingSound l.snd r.snd).mpr equal)))))
              (fun _ => checkBool (P := fun b => resultValid (Bool.rec (motive := fun _ => Scan) hit proceed b))
                compared (fun _ => True.intro)
                (fun equal =>
                  have costsAgree := (costSound leftCost rightCost).mp equal
                  let coverage := enqueueCoverage sameState stateSound child queue
                  have childCovered : coversPair child.states enqueued.visited :=
                    (coverage child.states).mpr (Or.inr (Or.inl (And.intro rfl rfl)))
                  finishRow (Option.some l) (Option.some r) enqueued
                    (fun p found => (coverage p).mpr (Or.inl found))
                    (fun _ includesChild _ => And.intro costsAgree (includesChild child.states childCovered)))))))
    actions pending

private def pendingCoversPair {State : Type u} {Action : Type v} {Reading : Type w}
    (p : PProd State State) (queue : PendingSearch State Action Reading) : Prop :=
  containsMatching (fun node => sameUnorderedPair p node.states) (queuedNodes queue)

private theorem containsMatchingAppend {A : Type u} (P : A → Prop) (xs ys : List A) :
    Iff (containsMatching P (xs.append ys)) (Or (containsMatching P xs) (containsMatching P ys)) :=
  List.rec (motive := fun entries => Iff (containsMatching P (entries.append ys))
      (Or (containsMatching P entries) (containsMatching P ys)))
    (Iff.intro Or.inr (fun found => found.elim False.elim (fun inRight => inRight)))
    (fun _ _ ih =>
      Iff.intro (fun found => found.elim (fun atHead => Or.inl (Or.inl atHead))
        (fun inRest => (ih.mp inRest).elim (fun inLeft => Or.inl (Or.inr inLeft)) Or.inr))
      (fun found => found.elim
        (fun inLeft => inLeft.elim Or.inl (fun inTail => Or.inr (ih.mpr (Or.inl inTail))))
        (fun inRight => Or.inr (ih.mpr (Or.inr inRight))))) xs

private def queueSubsetAfterScan {State : Type u} {Action : Type v} {Reading : Type w}
    (before after : PendingSearch State Action Reading) : Prop :=
  And (∀ p, pendingCoversPair p before → pendingCoversPair p after)
    (∀ p, coversPair p after.visited → Or (coversPair p before.visited) (pendingCoversPair p after))

private theorem enqueuePreservesQueueSubset {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (initial current : PendingSearch State Action Reading) (node : SearchNode State Action Reading)
    (subset : queueSubsetAfterScan initial current) :
    queueSubsetAfterScan initial (enqueueSearchNode sameState node current) :=
  let Queue := PendingSearch State Action Reading
  let added : Queue := ⟨current.front, List.cons node current.back, List.cons node.states current.visited⟩
  let skip := skipsSearchNode sameState node current
  checkBool (P := fun b => Eq skip b → queueSubsetAfterScan initial
      (Bool.rec (motive := fun _ => Queue) added current b)) skip
    (fun _ offered =>
      have queueAppended : Eq (queuedNodes added) ((queuedNodes current).append (List.cons node List.nil)) :=
        (congrArg (List.append current.front)
          (reverseOnto_append current.back List.nil (List.cons node List.nil))).trans
          (appendAssociative current.front (reverseOnto current.back List.nil) (List.cons node List.nil)).symm
      have coversAdded (p : PProd State State) :
          Or (pendingCoversPair p current) (sameUnorderedPair p node.states) → pendingCoversPair p added :=
        fun yes =>
          let accepts := fun (queued : SearchNode State Action Reading) => sameUnorderedPair p queued.states
          Eq.subst (motive := containsMatching accepts)
            queueAppended.symm ((containsMatchingAppend accepts
              (queuedNodes current) (List.cons node List.nil)).mpr
              (yes.elim Or.inl (fun new => Or.inr (Or.inl new))))
      have offeredCoverage (p : PProd State State) :
          coversPair p added.visited → Or (coversPair p current.visited) (sameUnorderedPair p node.states) :=
        fun covered =>
          let exact := (enqueueCoverage sameState stateSound node current p).mp
          let vote := fun bit => coversPair p (Bool.rec (motive := fun _ => Queue) added current bit).visited
          exact (Eq.subst (motive := vote) offered.symm covered)
      And.intro (fun p existing => coversAdded p (Or.inl (subset.left p existing)))
        (fun p found => (offeredCoverage p found).elim
          (fun earlier => (subset.right p earlier).elim Or.inl (fun waiting => Or.inr (coversAdded p (Or.inl waiting))))
          (fun fresh => Or.inr (coversAdded p (Or.inr fresh)))))
    (fun _ _ => subset) rfl

private theorem scanPreservesQueueSubset {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (sameReading : Reading → Reading → Bool) (sameCost : Int → Int → Bool)
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (node : SearchNode State Action Reading) (actions : List Action) (queue : PendingSearch State Action Reading) :
    Sum.casesOn (motive := fun _ => Prop) (scanNodeActions sameState sameReading sameCost step cost actions node queue)
      (fun _ => True) (queueSubsetAfterScan queue) :=
  let Queue := PendingSearch State Action Reading
  let Scan := Sum (ArchiveMismatch Action Reading) Queue
  let valid := fun (outcome : Scan) =>
    Sum.casesOn (motive := fun _ => Prop) outcome (fun _ => True) (queueSubsetAfterScan queue)
  let scan := fun actions => scanNodeActions sameState sameReading sameCost step cost actions node
  List.rec (motive := fun actions => ∀ current : Queue, queueSubsetAfterScan queue current →
      valid (scan actions current))
    (fun _ known => known)
    (fun action rest ih current known =>
      let left := node.states.fst
      let right := node.states.snd
      let fallback := scan rest current
      let onPair := fun (l r : PProd State Reading) =>
        let child := extendSearchNode node action l r
        Bool.rec (motive := fun _ => Scan) fallback
          (Bool.rec (motive := fun _ => Scan) (Sum.inl (searchNodeWitness child))
            (scan rest (enqueueSearchNode sameState child current)) (sameCost (cost left action) (cost right action)))
          (sameReading l.snd r.snd)
      let onLeft := fun (l : PProd State Reading) => Option.casesOn (motive := fun _ => Scan)
        (step right action) fallback (onPair l)
      have skip := ih current known
      checkOption (P := fun leftStep => valid (Option.casesOn (motive := fun _ => Scan) leftStep fallback onLeft))
        (step left action) skip (fun l _ =>
          checkOption (P := fun rightStep => valid (Option.casesOn (motive := fun _ => Scan) rightStep fallback (onPair l)))
            (step right action) skip (fun r _ =>
              let child := extendSearchNode node action l r
              let enqueued := enqueueSearchNode sameState child current
              let hit : Scan := Sum.inl (searchNodeWitness child)
              let next := scan rest enqueued
              let compared := sameCost (cost left action) (cost right action)
              let onReading := Bool.rec (motive := fun _ => Scan) hit next compared
              checkBool (P := fun bit => valid (Bool.rec (motive := fun _ => Scan) fallback onReading bit))
                (sameReading l.snd r.snd) (fun _ => skip) (fun _ =>
                  checkBool (P := fun bit => valid (Bool.rec (motive := fun _ => Scan) hit next bit))
                    compared (fun _ => True.intro)
                    (fun _ => ih enqueued (enqueuePreservesQueueSubset sameState stateSound queue current child known))))))
    actions queue (And.intro (fun _ found => found) (fun _ found => Or.inl found))

private def settledRow {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (p : PProd State State) (visited : List (PProd State State)) : Prop :=
  ∀ a, containsMatching (Eq a) actions → ∀ l r,
    Eq (step p.fst a) (Option.some l) → Eq (step p.snd a) (Option.some r) →
      Eq l.snd r.snd → And (Eq (cost p.fst a) (cost p.snd a)) (coversPair ⟨l.fst, r.fst⟩ visited)

private theorem allSearchNodesAt {A : Type u} (P : A → Prop) (xs : List A) (x : A) :
    allSearchNodes P xs → containsMatching (Eq x) xs → P x :=
  List.rec (motive := fun entries => allSearchNodes P entries → containsMatching (Eq x) entries → P x)
    (fun _ impossible => False.elim impossible)
    (fun _ _ ih good found => found.elim
      (fun atHead => Eq.subst (motive := P) atHead.symm good.left)
      (fun inTail => ih good.right inTail)) xs

private theorem scannedActionsSettleRow {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (p : PProd State State) (visited : List (PProd State State))
    (scanned : allSearchNodes (fun a => scannedActionCovered (step p.fst a) (step p.snd a)
      (cost p.fst a) (cost p.snd a) visited) actions) :
    settledRow step cost actions p visited :=
  fun a listed l _r hl hr reading =>
    let Certified := fun l r => scannedActionCovered l r (cost p.fst a) (cost p.snd a) visited
    have check := allSearchNodesAt (fun a => scannedActionCovered (step p.fst a) (step p.snd a)
      (cost p.fst a) (cost p.snd a) visited) actions a scanned listed
    have right := Eq.subst (motive := Certified (Option.some l)) hr
      (Eq.subst (motive := fun left => Certified left (step p.snd a)) hl check)
    right reading

private theorem settledRowMonotone {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (p : PProd State State) (before after : List (PProd State State))
    (preserved : preservesCoverage before after) (known : settledRow step cost actions p before) :
    settledRow step cost actions p after :=
  fun a listed l r hl hr read =>
    let evidence := known a listed l r hl hr read
    And.intro evidence.left (preserved ⟨l.fst, r.fst⟩ evidence.right)

private theorem diagonalRowSettled {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (p : PProd State State) (visited : List (PProd State State))
    (diagonal : Eq p.fst p.snd) : settledRow step cost actions p visited :=
  fun a _ _l r hl hr _ =>
    have agreement := hl.symm.trans ((congrArg (fun s => step s a) diagonal).trans hr)
    And.intro (congrArg (fun s => cost s a) diagonal)
      (Or.inl (congrArg (fun (result : Option (PProd State Reading)) => (result.getD r).fst) agreement))

private theorem matchingPairSettled {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (p q : PProd State State) (visited : List (PProd State State))
    (equivalent : sameUnorderedPair p q) (settled : settledRow step cost actions q visited) :
    settledRow step cost actions p visited :=
  let transfer := fun (x y : State) (a : Action) (successor : PProd State Reading) (same : Eq x y) =>
    fun (h : Eq (step x a) (Option.some successor)) => (congrArg (fun s => step s a) same).symm.trans h
  fun a listed l r hl hr reading =>
    equivalent.elim
      (fun same =>
        let result := settled a listed l r (transfer p.fst q.fst a l same.left hl)
          (transfer p.snd q.snd a r same.right hr) reading
        And.intro ((congrArg (fun s => cost s a) same.left).trans
          (result.left.trans (congrArg (fun s => cost s a) same.right).symm)) result.right)
      (fun reversed =>
        let result := settled a listed r l (transfer p.snd q.fst a r reversed.right hr)
          (transfer p.fst q.snd a l reversed.left hl) reading.symm
        And.intro ((congrArg (fun s => cost s a) reversed.left).trans
          (result.left.symm.trans (congrArg (fun s => cost s a) reversed.right).symm))
          (matchingPairCovered (p := ⟨l.fst, r.fst⟩) (q := ⟨r.fst, l.fst⟩) visited
            (Or.inr (And.intro rfl rfl)) result.right))

private theorem seedPreservesQueueSubset {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (starts : List State) (offset : Nat) (initial current : PendingSearch State Action Reading)
    (subset : queueSubsetAfterScan initial current) :
    queueSubsetAfterScan initial (seedSearchFrom sameState starts offset current) :=
  let Queue := PendingSearch State Action Reading
  have addFirst (state : State) (index : Nat) (rest : List State) :
      ∀ j (q : Queue), queueSubsetAfterScan initial q →
        queueSubsetAfterScan initial (seedSearchAfter sameState state index rest j q) :=
    List.rec (motive := fun states => ∀ j (q : Queue), queueSubsetAfterScan initial q →
      queueSubsetAfterScan initial (seedSearchAfter sameState state index states j q))
      (fun _ _ evidence => evidence)
      (fun other _ ih j q evidence =>
        let node : SearchNode State Action Reading := ⟨⟨state, other⟩, index, j, List.nil⟩
        ih j.succ (enqueueSearchNode sameState node q)
          (enqueuePreservesQueueSubset sameState stateSound initial q node evidence))
      rest
  List.rec (motive := fun states => ∀ i (q : Queue), queueSubsetAfterScan initial q →
      queueSubsetAfterScan initial (seedSearchFrom sameState states i q))
    (fun _ _ evidence => evidence)
    (fun state rest ih i q evidence =>
      ih i.succ (seedSearchAfter sameState state i rest i.succ q)
        (addFirst state i rest i.succ q evidence))
    starts offset current subset

private theorem popPreservesVisited {State : Type u} {Action : Type v} {Reading : Type w}
    (queue : PendingSearch State Action Reading) :
    Option.casesOn (motive := fun _ => Prop) (popSearchNode queue) True
      (fun picked => Eq picked.snd.visited queue.visited) :=
  let Queue := PendingSearch State Action Reading
  let Pop := Option (PProd (SearchNode State Action Reading) Queue)
  let valid (visited : List (PProd State State)) (picked : Pop) :=
    Option.casesOn (motive := fun _ => Prop) picked True (fun c => Eq c.snd.visited visited)
  let statement := fun (q : Queue) => valid q.visited (popSearchNode q)
  PendingSearch.rec (motive := statement) (fun front back visited =>
    let refill := fun nodes => List.casesOn (motive := fun _ => Pop) nodes Option.none
      (fun node rest => Option.some ⟨node, ⟨rest, List.nil, visited⟩⟩)
    List.casesOn (motive := fun nodes => statement ⟨nodes, back, visited⟩) front
      (List.casesOn (motive := fun nodes => valid visited (refill nodes))
        (reverseOnto back List.nil) True.intro (fun _ _ => rfl))
      (fun _ _ => rfl)) queue

private theorem popDescribesPendingPairs {State : Type u} {Action : Type v} {Reading : Type w}
    (queue : PendingSearch State Action Reading) (p : PProd State State) :
    Option.casesOn (motive := fun _ => Prop) (popSearchNode queue)
      (pendingCoversPair p queue → False)
      (fun picked => pendingCoversPair p queue →
        Or (sameUnorderedPair p picked.fst.states) (pendingCoversPair p picked.snd)) :=
  let Node := SearchNode State Action Reading
  let Queue := PendingSearch State Action Reading
  let Head := Option (PProd Node (List Node))
  let Pop := Option (PProd Node Queue)
  let takes := fun (nodes : List Node) => List.casesOn (motive := fun _ => Head)
    nodes Option.none (fun node rest => Option.some (PProd.mk node rest))
  let toNodes : Pop → Head := Option.map (fun picked => PProd.mk picked.fst (queuedNodes picked.snd))
  let matchesNode := fun (node : Node) => sameUnorderedPair p node.states
  let valid := fun (nodes : List Node) (picked : Head) =>
    containsMatching matchesNode nodes → Option.casesOn (motive := fun _ => Prop) picked False
      (fun pair => Or (matchesNode pair.fst) (containsMatching matchesNode pair.snd))
  have headValid := List.casesOn (motive := fun nodes => valid nodes (takes nodes))
    (queuedNodes queue) (fun impossible => impossible) (fun _ _ elsewhere => elsewhere)
  have popValid := Eq.subst (motive := valid (queuedNodes queue)) (queuedNodes_pop queue).symm headValid
  (Option.casesOn (motive := fun picked : Pop => valid (queuedNodes queue) (toNodes picked) →
      Option.casesOn (motive := fun _ => Prop) picked (pendingCoversPair p queue → False)
        (fun pair => pendingCoversPair p queue →
          Or (sameUnorderedPair p pair.fst.states) (pendingCoversPair p pair.snd)))
    (popSearchNode queue) (fun exact => exact) (fun _ exact => exact)) popValid

private def queueClassifiesPairs {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (queue : PendingSearch State Action Reading) : Prop :=
  ∀ p, coversPair p queue.visited →
    Or (settledRow step cost actions p queue.visited) (pendingCoversPair p queue)

private theorem seedsClassifyPairs {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (starts : List State) :
    queueClassifiesPairs step cost actions (seedSearch sameState starts) :=
  let empty : PendingSearch State Action Reading := ⟨List.nil, List.nil, List.nil⟩
  let seeds := seedSearch sameState starts
  have covers := seedPreservesQueueSubset sameState stateSound starts Nat.zero empty empty
    (And.intro (fun _ p => p) (fun _ p => Or.inl p))
  fun p known => (covers.right p known).elim
    (fun pre => pre.elim
      (fun diagonal => Or.inl (diagonalRowSettled step cost actions p seeds.visited diagonal))
      (fun impossible => False.elim impossible))
    (fun waiting => Or.inr waiting)

private theorem completedRowClassifiesPairs {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (before : PendingSearch State Action Reading)
    (picked : PProd (SearchNode State Action Reading) (PendingSearch State Action Reading))
    (pickedEq : Eq (popSearchNode before) (Option.some picked))
    (known : queueClassifiesPairs step cost actions before) (next : PendingSearch State Action Reading)
    (subset : queueSubsetAfterScan picked.snd next)
    (includesBefore : preservesCoverage picked.snd.visited next.visited)
    (scanned : allSearchNodes (fun a =>
      scannedActionCovered (step picked.fst.states.fst a) (step picked.fst.states.snd a)
        (cost picked.fst.states.fst a) (cost picked.fst.states.snd a) next.visited) actions) :
    queueClassifiesPairs step cost actions next :=
  let Popped := Option (PProd (SearchNode State Action Reading) (PendingSearch State Action Reading))
  have sameVisited : Eq picked.snd.visited before.visited :=
    Eq.subst (motive := fun (out : Popped) => Option.casesOn (motive := fun _ => Prop) out True
      (fun picked => Eq picked.snd.visited before.visited)) pickedEq (popPreservesVisited before)
  have headSettled := scannedActionsSettleRow step cost actions picked.fst.states next.visited scanned
  fun p present =>
    let splitPending := fun (out : Popped) => Option.casesOn (motive := fun _ => Prop) out
      (pendingCoversPair p before → False) (fun picked => pendingCoversPair p before →
        Or (sameUnorderedPair p picked.fst.states) (pendingCoversPair p picked.snd))
    have split := Eq.subst (motive := splitPending) pickedEq (popDescribesPendingPairs before p)
    (subset.right p present).elim
      (fun old => (known p (Eq.subst (motive := coversPair p) sameVisited old)).elim
        (fun settled => Or.inl (settledRowMonotone step cost actions p picked.snd.visited next.visited includesBefore
          (Eq.subst (motive := settledRow step cost actions p) sameVisited.symm settled)))
        (fun stillPending => (split stillPending).elim
          (fun justScanned => Or.inl (matchingPairSettled step cost actions p picked.fst.states
            next.visited justScanned headSettled))
          (fun remaining => Or.inr (subset.left p remaining))))
      (fun fresh => Or.inr fresh)

private def closedCoverage {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (initial : List (PProd State State)) : Prop :=
  Exists (fun keys : List (PProd State State) => And (preservesCoverage initial keys)
    (∀ p, coversPair p keys → settledRow step cost actions p keys))

private theorem emptyQueueClosed {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (queue : PendingSearch State Action Reading)
    (known : queueClassifiesPairs step cost actions queue)
    (empty : Eq (popSearchNode queue) Option.none) : closedCoverage step cost actions queue.visited :=
  let Popped := Option (PProd (SearchNode State Action Reading) (PendingSearch State Action Reading))
  let noPending := fun (p : PProd State State) (result : Popped) =>
    Option.casesOn (motive := fun _ => Prop) result (pendingCoversPair p queue → False)
      (fun picked => pendingCoversPair p queue →
        Or (sameUnorderedPair p picked.fst.states) (pendingCoversPair p picked.snd))
  Exists.intro queue.visited (And.intro (fun _ present => present)
    (fun p present => (known p present).elim (fun settled => settled)
      (fun waiting => False.elim ((Eq.subst (motive := noPending p) empty (popDescribesPendingPairs queue p)) waiting))))

private theorem runExhaustionClosesPairs {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (sameCost : Int → Int → Bool)
    (costSound : ∀ x y, Iff (Eq (sameCost x y) Bool.true) (Eq x y))
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (fuel : Nat) (initial : PendingSearch State Action Reading)
    (known : queueClassifiesPairs step cost actions initial) :
    ArchiveSearchResult.rec (motive := fun _ => Prop) (closedCoverage step cost actions initial.visited)
      (fun _ => True) True (runArchiveSearch sameState sameReading sameCost step cost actions fuel initial) :=
  let Queue := PendingSearch State Action Reading
  let Popped := Option (PProd (SearchNode State Action Reading) Queue)
  let Result := ArchiveSearchResult Action Reading
  let Scan := Sum (ArchiveMismatch Action Reading) Queue
  let covered := closedCoverage step cost actions
  let valid := fun (q : Queue) (result : Result) =>
    ArchiveSearchResult.rec (motive := fun _ => Prop) (covered q.visited) (fun _ => True) True result
  let stepScan := scanNodeActions sameState sameReading sameCost step cost actions
  let run := runArchiveSearch sameState sameReading sameCost step cost actions
  let invariant := queueClassifiesPairs step cost actions
  Nat.rec (motive := fun n => ∀ queue : Queue, invariant queue → valid queue (run n queue))
    (fun queue earlier =>
      let first := popSearchNode queue
      (Option.casesOn (motive := fun picked : Popped => Eq first picked → valid queue
          (Option.casesOn (motive := fun _ => Result) picked ArchiveSearchResult.exhausted
            (fun _ => ArchiveSearchResult.fuelExhausted)))
        first (emptyQueueClosed step cost actions queue earlier) (fun _ _ => True.intro)) rfl)
    (fun n ih queue earlier =>
      let first := popSearchNode queue
      (Option.casesOn (motive := fun picked : Popped => Eq first picked →
          valid queue (scanNext stepScan (run n) picked)) first
        (emptyQueueClosed step cost actions queue earlier)
        (fun picked popped =>
          let node := picked.fst
          let pending := picked.snd
          let scanned := stepScan node pending
          let pendingCovered := fun (next : Queue) => And (preservesCoverage pending.visited next.visited)
            (allSearchNodes (fun a => scannedActionCovered (step node.states.fst a) (step node.states.snd a)
              (cost node.states.fst a) (cost node.states.snd a) next.visited) actions)
          let validScan := fun (out : Scan) => Sum.casesOn (motive := fun _ => Prop) out (fun _ => True) pendingCovered
          let validSubset := fun (out : Scan) => Sum.casesOn (motive := fun _ => Prop) out (fun _ => True)
            (queueSubsetAfterScan pending)
          let outcome := fun (out : Scan) => Sum.casesOn (motive := fun _ => Result) out
            ArchiveSearchResult.mismatch (run n)
          (Sum.casesOn (motive := fun out => validScan out → validSubset out → valid queue (outcome out))
            scanned (fun _ _ _ => True.intro)
            (fun next coverage subset =>
              let allNext := completedRowClassifiesPairs step cost actions queue picked popped earlier next
                subset coverage.left coverage.right
              (ArchiveSearchResult.rec (motive := fun res => valid next res → valid queue res)
                (fun closure => closure.elim (fun visited certificate =>
                  let PoppedVisited := fun (picked : Popped) => Option.casesOn (motive := fun _ => Prop)
                    picked True (fun taken => Eq taken.snd.visited queue.visited)
                  have identical := Eq.subst (motive := PoppedVisited) popped (popPreservesVisited queue)
                  Exists.intro visited (And.intro
                    (fun p seeded => certificate.left p
                      (coverage.left p (Eq.subst (motive := coversPair p) identical.symm seeded)))
                    certificate.right)))
                (fun _ _ => True.intro) (fun _ => True.intro) (run n next)) (ih next allNext)))
            (scanRowCoverage sameState stateSound sameReading readingSound sameCost costSound
              step cost node actions pending)
            (scanPreservesQueueSubset sameState stateSound sameReading sameCost step cost node actions pending))) rfl)
    fuel initial known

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


/-- A mismatch uses at least one action and at most as many actions as the
    search's budget of pair scans. -/
theorem searchArchiveClock_length_bounds {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (sameReading : Reading → Reading → Bool)
    (sameCost : Int → Int → Bool) (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (actions : List Action) (starts : List State) (fuel : Nat)
    (witness : ArchiveMismatch Action Reading)
    (found : Eq (searchArchiveClock sameState sameReading sameCost step cost actions starts fuel)
      (ArchiveSearchResult.mismatch witness)) :
    And (Nat.le Nat.one witness.archive.length) (Nat.le witness.archive.length fuel) :=
  let Queue := PendingSearch State Action Reading
  let Result := ArchiveSearchResult Action Reading
  let Popped := Option (PProd (SearchNode State Action Reading) Queue)
  let scan := scanNodeActions sameState sameReading sameCost step cost actions
  let run := runArchiveSearch sameState sameReading sameCost step cost actions
  let lengthWithin := fun (lo hi : Nat) (hit : ArchiveMismatch Action Reading) =>
    And (Nat.le lo.succ hit.archive.length) (Nat.le hit.archive.length hi)
  let valid := fun (lo hi : Nat) (res : Result) => ArchiveSearchResult.rec (motive := fun _ => Prop)
    True (lengthWithin lo hi) True res
  have boundedRun : ∀ (n lo hi : Nat) (queue : Queue),
      Nat.le hi (Nat.succ lo) → orderedDepths lo hi (queuedNodes queue) → valid lo (hi.add n) (run n queue) :=
    Nat.rec (motive := fun n => ∀ (lo hi : Nat) (queue : Queue),
        Nat.le hi (Nat.succ lo) → orderedDepths lo hi (queuedNodes queue) → valid lo (hi.add n) (run n queue))
      (fun lo hi queue _ _ => Option.casesOn
        (motive := fun picked : Popped => valid lo (hi.add Nat.zero)
          (Option.casesOn (motive := fun _ => Result) picked ArchiveSearchResult.exhausted
            (fun _ => ArchiveSearchResult.fuelExhausted)))
        (popSearchNode queue) True.intro (fun _ => True.intro))
      (fun n ih lo hi queue span ordered =>
        let goodPop := fun (picked : Popped) => Option.casesOn (motive := fun _ => Prop) picked True
          (fun pair => And (Nat.le lo (nodeDepth pair.fst))
            (orderedDepths (nodeDepth pair.fst) hi (queuedNodes pair.snd)))
        checkOption (P := fun picked => valid lo (hi.add n.succ) (scanNext scan (run n) picked))
          (popSearchNode queue) True.intro (fun picked pickedEq =>
            let node := picked.fst
            let rest := picked.snd
            let d := nodeDepth node
            have evidence : goodPop (Option.some picked) := Eq.subst (motive := goodPop) pickedEq
              (popOrderedDepths queue lo hi ordered)
            have dUpper := orderedDepthsBound d hi (queuedNodes rest) evidence.right
            have depthSpan : Nat.le hi lo.succ := span
            have lowerSteps : Nat.le lo.succ d.succ := Nat.succ_le_succ evidence.left
            have room := widenDepthBound d hi d.succ (queuedNodes rest)
              (Nat.le_trans depthSpan lowerSteps) evidence.right
            let validRow := fun (out : Sum (ArchiveMismatch Action Reading) Queue) =>
              Sum.casesOn (motive := fun _ => Prop) out (fun hit => Eq hit.archive.length d.succ)
                (fun next => orderedDepths d d.succ (queuedNodes next))
            have fixedRow := scanPreservesDepths sameState sameReading sameCost step cost actions node rest room
            let result := fun out => Sum.casesOn (motive := fun _ => Result)
              out ArchiveSearchResult.mismatch (run n)
            have shifted (upper : Nat) : Eq (upper.succ.add n) (upper.add n.succ) :=
              (Nat.succ_add upper n).trans (Nat.add_succ upper n).symm
            (Sum.casesOn (motive := fun out => validRow out → valid lo (hi.add n.succ) (result out))
              (scan node rest)
              (fun _ atDepth =>
                have hUpper : Nat.le d.succ (hi.add n.succ) :=
                  Eq.subst (motive := fun bound => Nat.le d.succ bound) (shifted hi)
                    (Nat.le_trans (Nat.succ_le_succ dUpper) (Nat.le_add_right hi.succ n))
                Eq.subst (motive := fun len => And (Nat.le lo.succ len) (Nat.le len (hi.add n.succ)))
                  atDepth.symm (And.intro (Nat.succ_le_succ evidence.left) hUpper))
              (fun next depths =>
                let widen := fun res => valid d (d.succ.add n) res → valid lo (hi.add n.succ) res
                (ArchiveSearchResult.rec (motive := widen)
                  (fun v => v)
                  (fun _hit v => And.intro (Nat.le_trans lowerSteps v.left)
                    (Nat.le_trans v.right (Eq.subst (motive := fun bound => Nat.le (d.succ.add n) bound)
                      (shifted hi) (Nat.add_le_add_right (Nat.succ_le_succ dUpper) n))))
                  (fun v => v) (run n next)) (ih d d.succ next (Nat.le_refl d.succ) depths))) fixedRow))
  let seeds := seedSearch sameState starts
  have verified := boundedRun fuel Nat.zero Nat.zero seeds (Nat.le.step (Nat.le_refl Nat.zero)) (seedSearchDepths sameState starts)
  have bounds : lengthWithin Nat.zero (Nat.zero.add fuel) witness :=
    Eq.subst (motive := valid Nat.zero (Nat.zero.add fuel)) found verified
  And.intro bounds.left (Eq.subst (motive := fun hi => Nat.le witness.archive.length hi)
    (Nat.zero_add fuel) bounds.right)

/-- If the queue drains and the action list enumerates all actions, successful
    replays from any two indexed starts have the same total cost. -/
theorem searchArchiveClock_exhausted_replay_agreement {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (sameCost : Int → Int → Bool)
    (costSound : ∀ x y, Iff (Eq (sameCost x y) Bool.true) (Eq x y))
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (starts : List State) (fuel : Nat)
    (actionsComplete : ∀ a, Exists (fun j => Eq (archiveStartAt actions j) (Option.some a)))
    (exhausted : Eq (searchArchiveClock sameState sameReading sameCost step cost actions starts fuel)
      ArchiveSearchResult.exhausted)
    (archive : List (PProd Action Reading)) (i j : Nat) (x y : State) (left right : Int)
    (atI : Eq (archiveStartAt starts i) (Option.some x))
    (atJ : Eq (archiveStartAt starts j) (Option.some y))
    (replayI : Eq (replayArchiveClock step cost sameReading archive x) (Option.some left))
    (replayJ : Eq (replayArchiveClock step cost sameReading archive y) (Option.some right)) : Eq left right :=
  let seed : PendingSearch State Action Reading := seedSearch sameState starts
  let certificate := fun (outcome : ArchiveSearchResult Action Reading) =>
    ArchiveSearchResult.rec (motive := fun _ => Prop) (closedCoverage step cost actions seed.visited)
      (fun _ => True) True outcome
  have verified : closedCoverage step cost actions seed.visited :=
    Eq.subst (motive := certificate) exhausted
      (runExhaustionClosesPairs sameState stateSound sameReading readingSound sameCost costSound
        step cost actions fuel seed (seedsClassifyPairs sameState stateSound step cost actions starts))
  verified.elim (fun keys evidence =>
    let related := fun (a b : State) => coversPair ⟨a, b⟩ keys
    have initial : related x y := evidence.left ⟨x, y⟩
      (seedSearchCoversIndexedPair (Action := Action) (Reading := Reading) sameState stateSound starts i j x y atI atJ)
    have allSteps (p q : State) (a : Action) (l r : PProd State Reading) :
        related p q → Eq (step p a) (Option.some l) → Eq (step q a) (Option.some r) →
          Eq l.snd r.snd → And (Eq (cost p a) (cost q a)) (related l.fst r.fst) :=
      fun here hl hr readings => (actionsComplete a).elim (fun index atIndex =>
        evidence.right ⟨p, q⟩ here a (lookupYieldsMember actions index a atIndex) l r hl hr readings)
    archiveClocks_agree_of_synchronizedClosure step cost related allSteps archive x y left right initial
      ((replayArchiveClock_correct_iff step cost sameReading readingSound archive x left).mp replayI)
      ((replayArchiveClock_correct_iff step cost sameReading readingSound archive y right).mp replayJ))

end Omega.Computability
