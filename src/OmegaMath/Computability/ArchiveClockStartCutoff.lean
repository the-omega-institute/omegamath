/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchiveClockAmbiguity
import all OmegaMath.Computability.ArchiveClockApproximation
import all OmegaMath.Computability.ArchiveClockSearch

/-! Omega original.

If `k` of the `n` listed states are allowed starts and some record is ambiguous, one of length at
most `1 + n(n-1)/2 - k(k-1)/2` is. Actions and readings may be infinite in number.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability
open Omega
universe u v w

section Lists
variable {S : Type u}

private theorem member_of_matching {x : S} {l : List S} (found : containsMatching (Eq x) l) :
    List.Mem x l :=
  (archiveStartAt_mem_iff x l).mpr (memberHasArchiveIndex l x found)

private theorem matchingOrNot {X : Type u} {P : X → Prop} (test : ∀ x, Or (P x) (Not (P x)))
    (l : List X) : Or (containsMatching P l) (Not (containsMatching P l)) :=
  List.rec (motive := fun l => Or (containsMatching P l) (Not (containsMatching P l)))
    (Or.inr (fun no => no))
    (fun y _ ih => (test y).elim (fun yes => Or.inl (Or.inl yes)) (fun no => ih.elim
      (fun found => Or.inl (Or.inr found))
      (fun none => Or.inr (fun found => found.elim no none)))) l

private theorem pairOrNot (same : ∀ x y : S, Or (Eq x y) (Not (Eq x y))) (p q : PProd S S) :
    Or (sameUnorderedPair p q) (Not (sameUnorderedPair p q)) :=
  have both {a b c d : S} : Or (And (Eq a b) (Eq c d)) (Not (And (Eq a b) (Eq c d))) :=
    (same a b).elim (fun left => (same c d).elim (fun right => Or.inl (And.intro left right))
      (fun no => Or.inr (fun h => no h.right))) (fun no => Or.inr (fun h => no h.left))
  both.elim (fun yes => Or.inl (Or.inl yes)) (fun no => both.elim (fun yes => Or.inl (Or.inr yes))
    (fun none => Or.inr (fun h => h.elim no none)))

/-- If `P x` cannot be refuted for any `x`, then neither can the statement that all entries of a
    list satisfy `P`. -/
private theorem refuteAll {X : Type u} {P : X → Prop} (each : ∀ x, Not (Not (P x))) (l : List X) :
    Not (Not (∀ x, List.Mem x l → P x)) :=
  List.rec (motive := fun l => Not (Not (∀ x, List.Mem x l → P x)))
    (fun no => no (fun _ h => False.elim (List.not_mem_nil h)))
    (fun y _ ih no => ih (fun all => each y (fun hy => no (fun x hx => (List.mem_cons.mp hx).elim
      (fun here => Eq.subst (motive := P) here.symm hy) (all x))))) l

private theorem distinctAppend (xs ys : List (PProd S S)) (hx : visitPairsDistinct xs)
    (hy : visitPairsDistinct ys) (apart : ∀ p, containsMatching (Eq p) xs →
      Not (containsMatching (sameUnorderedPair p) ys)) : visitPairsDistinct (xs.append ys) :=
  List.rec (motive := fun xs => visitPairsDistinct xs → (∀ p, containsMatching (Eq p) xs →
      Not (containsMatching (sameUnorderedPair p) ys)) → visitPairsDistinct (xs.append ys))
    (fun _ _ => hy)
    (fun p rest ih hx apart => And.intro hx.left (And.intro
      (fun found => ((containsMatchingAppend _ rest ys).mp found).elim hx.right.left
        (apart p (Or.inl rfl)))
      (ih hx.right.right (fun q hq => apart q (Or.inr hq))))) xs hx apart

private theorem pairsWith_member {x : S} {p : PProd S S} {rest : List S}
    (found : containsMatching (sameUnorderedPair p) (pairsWith x rest)) :
    Exists (fun y => And (containsMatching (Eq y) rest) (sameUnorderedPair p ⟨x, y⟩)) :=
  List.rec (motive := fun rest => containsMatching (sameUnorderedPair p) (pairsWith x rest) →
      Exists (fun y => And (containsMatching (Eq y) rest) (sameUnorderedPair p ⟨x, y⟩)))
    (fun no => False.elim no)
    (fun y _ ih found => found.elim
      (fun here => Exists.intro y (And.intro (Or.inl rfl) here))
      (fun later => (ih later).elim fun z hz =>
        Exists.intro z (And.intro (Or.inr hz.left) hz.right))) rest found

private theorem enumerated_member {p : PProd S S} {l : List S}
    (found : containsMatching (sameUnorderedPair p) (enumerateUnorderedPairs l)) :
    And (containsMatching (Eq p.fst) l) (containsMatching (Eq p.snd) l) :=
  List.rec (motive := fun l => containsMatching (sameUnorderedPair p) (enumerateUnorderedPairs l) →
      And (containsMatching (Eq p.fst) l) (containsMatching (Eq p.snd) l))
    (fun no => False.elim no)
    (fun x rest ih found =>
      ((containsMatchingAppend _ (pairsWith x rest) (enumerateUnorderedPairs rest)).mp found).elim
        (fun first => (pairsWith_member first).elim fun _ hy => hy.right.elim
          (fun same => And.intro (Or.inl same.left) (Or.inr
            (containsMatchingImplies rest (fun _ e => same.right.trans e) hy.left)))
          (fun swapped => And.intro (Or.inr
            (containsMatchingImplies rest (fun _ e => swapped.left.trans e) hy.left))
            (Or.inl swapped.right)))
        (fun later => And.intro (Or.inr (ih later).left) (Or.inr (ih later).right))) l found

private theorem pairsWith_distinct (x : S) (rest : List S)
    (fresh : Not (containsMatching (Eq x) rest)) (once : List.Nodup rest) :
    visitPairsDistinct (pairsWith x rest) :=
  List.rec (motive := fun rest => Not (containsMatching (Eq x) rest) → List.Nodup rest →
      visitPairsDistinct (pairsWith x rest))
    (fun _ _ => True.intro)
    (fun _ rest ih fresh once => And.intro (fun same => fresh (Or.inl same)) (And.intro
      (fun again => (pairsWith_member again).elim fun _ hz => hz.right.elim
        (fun same => (List.nodup_cons.mp once).left (member_of_matching
          (containsMatchingImplies rest (fun _ e => same.right.trans e) hz.left)))
        (fun swapped => fresh (Or.inl swapped.right.symm)))
      (ih (fun later => fresh (Or.inr later)) (List.nodup_cons.mp once).right))) rest fresh once

private theorem enumerated_distinct (l : List S) (once : List.Nodup l) :
    visitPairsDistinct (enumerateUnorderedPairs l) :=
  List.rec (motive := fun l => List.Nodup l → visitPairsDistinct (enumerateUnorderedPairs l))
    (fun _ => True.intro)
    (fun x rest ih once =>
      let parts := List.nodup_cons.mp once
      have fresh := fun found => parts.left (member_of_matching found)
      distinctAppend (pairsWith x rest) (enumerateUnorderedPairs rest)
      (pairsWith_distinct x rest fresh parts.right) (ih parts.right)
      (fun _ hp later => (pairsWith_member (containsMatchingImplies (pairsWith x rest)
        (fun _ e => Or.inl (And.intro (congrArg PProd.fst e) (congrArg PProd.snd e))) hp)).elim
        fun _ hy =>
        hy.right.elim
          (fun same => fresh (containsMatchingImplies rest
            (fun _ e => same.left.symm.trans e) (enumerated_member later).left))
          (fun swapped => fresh (containsMatchingImplies rest
            (fun _ e => swapped.right.symm.trans e) (enumerated_member later).right)))) l once

/-- Distinct pairs that are not inside a given set of states leave room for the pairs inside. -/
private theorem outsidePairsBound (states chosen : List S)
    (all : ∀ x, containsMatching (Eq x) states) (once : List.Nodup chosen)
    (visited : List (PProd S S)) (distinct : visitPairsDistinct visited)
    (outside : ∀ p, containsMatching (Eq p) visited →
      Not (And (containsMatching (Eq p.fst) chosen) (containsMatching (Eq p.snd) chosen))) :
    Nat.le (visited.length.add (archiveStatePairBudget chosen.length))
      (archiveStatePairBudget states.length) :=
  let inside := enumerateUnorderedPairs chosen
  let both := visited.append inside
  have apart : visitPairsDistinct both := distinctAppend visited inside distinct
    (enumerated_distinct chosen once) (fun p hp found => outside p hp (enumerated_member found))
  have bound := enumeratesAllDistinctPairsLength both (enumerateUnorderedPairs states) apart
    (fun p found => enumerateUnorderedPairsCovers states p.fst p.snd (all p.fst) (all p.snd)
      (distinctEntryHasDifferentStates p both apart found))
  Eq.subst (motive := fun n => Nat.le n (archiveStatePairBudget states.length))
    ((List.length_append (as := visited) (bs := inside)).trans
      (congrArg visited.length.add (pairEnumerationLength chosen)))
    (Eq.subst (motive := Nat.le both.length) (pairEnumerationLength states) bound)

end Lists

section Cutoff
variable {S : Type u} {A : Type v} {B : Type w}
variable (step : S → A → Option (PProd S B)) (cost : S → A → Int) (eqB : B → B → Bool)

/-- From every pair of the list some record, as long as the rest of the list from there on,
    replays with different costs. -/
private def trail (pairs : List (PProd S S)) : Prop :=
  List.rec (motive := fun _ => Prop) True (fun p rest later => And
    (Exists (fun record : List (PProd A B) => And (Eq record.length rest.length.succ)
      (archiveReplaysDiffer step cost eqB record p.fst p.snd))) later) pairs

/-- The pairs are distinct and none lies inside the set of allowed states. -/
private def cleanPairs (allowed : S → Prop) (pairs : List (PProd S S)) : Prop :=
  And (visitPairsDistinct pairs)
    (∀ p, containsMatching (Eq p) pairs → Not (And (allowed p.fst) (allowed p.snd)))

/-- Either a trail through distinct pairs outside the allowed set starts at the given pair, or
    one starts right after a pair of allowed states. -/
private def shortened (allowed : S → Prop) (x y : S) : Prop :=
  Or (Exists (fun rest : List (PProd S S) =>
      And (cleanPairs allowed (List.cons ⟨x, y⟩ rest))
        (trail step cost eqB (List.cons ⟨x, y⟩ rest))))
    (Exists (fun x' => Exists (fun y' => Exists (fun rest : List (PProd S S) =>
      And (And (allowed x') (allowed y')) (And (cleanPairs allowed rest)
        (trail step cost eqB (List.cons ⟨x', y'⟩ rest)))))))

private theorem trailSuffix (before after : List (PProd S S))
    (h : trail step cost eqB (before.append after)) : trail step cost eqB after :=
  List.rec (motive := fun before => trail step cost eqB (before.append after) →
      trail step cost eqB after) (fun h => h) (fun _ _ ih h => ih h.right) before h

private theorem distinctSuffix (before after : List (PProd S S))
    (h : visitPairsDistinct (before.append after)) : visitPairsDistinct after :=
  List.rec (motive := fun before => visitPairsDistinct (before.append after) →
      visitPairsDistinct after) (fun h => h) (fun _ _ ih h => ih h.right.right) before h

private theorem shortenedStep {allowed : S → Prop}
    (allowedOrNot : ∀ x, Or (allowed x) (Not (allowed x)))
    (seen : ∀ (p : PProd S S) (l : List (PProd S S)),
      Or (containsMatching (sameUnorderedPair p) l)
        (Not (containsMatching (sameUnorderedPair p) l)))
    {x y : S} (rest : List (PProd S S)) (clean : cleanPairs allowed rest)
    (path : trail step cost eqB (List.cons ⟨x, y⟩ rest)) : shortened step cost eqB allowed x y :=
  have different : Not (Eq x y) := path.left.elim fun _ h =>
    archiveReplaysDiffer_ne step cost eqB h.right
  have whenOutside (out : Not (And (allowed x) (allowed y))) :
      shortened step cost eqB allowed x y :=
    (seen ⟨x, y⟩ rest).elim
      (fun again => (splitAtMatching _ rest again).elim fun before hb => hb.elim fun q hq =>
        hq.elim fun after parts =>
        have pathAt : trail step cost eqB (List.cons q after) := trailSuffix step cost eqB before _
          (Eq.subst (motive := trail step cost eqB) parts.left path.right)
        have cleanAt : visitPairsDistinct (List.cons q after) := distinctSuffix before _
          (Eq.subst (motive := visitPairsDistinct) parts.left clean.left)
        have within (p : PProd S S) (hp : containsMatching (Eq p) after) :
            containsMatching (Eq p) rest :=
          Eq.subst (motive := containsMatching (Eq p)) parts.left.symm
            ((containsMatchingAppend _ before _).mpr (Or.inr (Or.inr hp)))
        Or.inl (Exists.intro after (And.intro
          (And.intro (And.intro different (And.intro
            (fun found => cleanAt.right.left (containsMatchingImplies after
              (fun _ e => matchingPairTrans (samePairSymmetric _ _ parts.right) e) found))
            cleanAt.right.right))
            (fun p hp => hp.elim
              (fun here => Eq.subst (motive := fun q : PProd S S =>
                Not (And (allowed q.fst) (allowed q.snd))) here.symm out)
              (fun later => clean.right p (within p later))))
          (And.intro (pathAt.left.elim fun record h => Exists.intro record (And.intro h.left
            (parts.right.elim
              (fun same => Eq.subst (motive := fun x => archiveReplaysDiffer step cost eqB record
                  x y) same.left.symm (Eq.subst (motive := archiveReplaysDiffer step cost eqB
                    record q.fst) same.right.symm h.right))
              (fun swapped => Eq.subst (motive := fun x => archiveReplaysDiffer step cost eqB
                  record x y) swapped.left.symm (Eq.subst (motive := archiveReplaysDiffer step cost
                    eqB record q.snd) swapped.right.symm
                      (archiveReplaysDiffer_symm step cost eqB h.right))))))
            pathAt.right))))
      (fun fresh => Or.inl (Exists.intro rest (And.intro
        (And.intro (And.intro different (And.intro fresh clean.left))
          (fun p hp => hp.elim (fun here => Eq.subst (motive := fun q : PProd S S =>
              Not (And (allowed q.fst) (allowed q.snd))) here.symm out) (clean.right p))) path)))
  (allowedOrNot x).elim
    (fun hx => (allowedOrNot y).elim
      (fun hy => Or.inr (Exists.intro x (Exists.intro y (Exists.intro rest
        (And.intro (And.intro hx hy) (And.intro clean path))))))
      (fun no => whenOutside (fun both => no both.right)))
    (fun no => whenOutside (fun both => no both.left))

private theorem shortens {allowed : S → Prop}
    (allowedOrNot : ∀ x, Or (allowed x) (Not (allowed x)))
    (seen : ∀ (p : PProd S S) (l : List (PProd S S)),
      Or (containsMatching (sameUnorderedPair p) l)
        (Not (containsMatching (sameUnorderedPair p) l)))
    (record : List (PProd A B)) : ∀ x y, archiveReplaysDiffer step cost eqB record x y →
      shortened step cost eqB allowed x y :=
  List.rec (motive := fun record => ∀ x y, archiveReplaysDiffer step cost eqB record x y →
      shortened step cost eqB allowed x y)
    (fun _ _ h => False.elim (archiveReplaysDiffer_nil step cost eqB h))
    (fun entry _ ih _ _ h => (archiveReplaysDiffer_cases step cost eqB h).elim
      fun l hl => hl.elim fun r h => h.right.right.elim
        (fun different => shortenedStep step cost eqB allowedOrNot seen List.nil
          (And.intro True.intro (fun _ no => False.elim no))
          (And.intro (Exists.intro (List.cons entry List.nil) (And.intro rfl
            (archiveReplaysDiffer_single step cost eqB h.left h.right.left different)))
            True.intro))
        (fun equal => (ih l.fst r.fst equal.right).elim
          (fun found => found.elim fun _ hr => shortenedStep step cost eqB allowedOrNot seen _
            hr.left
            (And.intro (hr.right.left.elim fun record hw => Exists.intro (List.cons entry record)
              (And.intro (congrArg Nat.succ hw.left)
                (archiveReplaysDiffer_cons step cost eqB h.left h.right.left equal.left
                  hw.right))) hr.right))
          Or.inr)) record

private theorem withinStartCutoff (same : ∀ x y : S, Or (Eq x y) (Not (Eq x y)))
    (starts chosen states : List S)
    (allStates : ∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x)))
    (chosenAllowed : ∀ i x, Eq (archiveStartAt chosen i) (Option.some x) →
      Exists (fun j => Eq (archiveStartAt starts j) (Option.some x)))
    (chosenOnce : ∀ i j x, Eq (archiveStartAt chosen i) (Option.some x) →
      Eq (archiveStartAt chosen j) (Option.some x) → Eq i j) {h : Nat}
    (found : allowedReplayAmbiguityWithin step cost eqB
      (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x))) h) :
    allowedReplayAmbiguityWithin step cost eqB
      (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
      ((archiveStatePairBudget states.length).sub (archiveStatePairBudget chosen.length)).succ :=
  let allowed := fun x : S => containsMatching (Eq x) starts
  let listed := fun x (hx : Exists (fun i => Eq (archiveStartAt starts i) (Option.some x))) =>
    hx.elim fun i hi => lookupYieldsMember starts i x hi
  found.elim fun x hx => hx.elim fun y hy =>
  ((replayAmbiguityWithin_iff step cost eqB x y h).mp hy.right.right).elim fun record hr =>
  (shortens step cost eqB (allowed := allowed) (fun x => matchingOrNot (same x) starts)
    (fun p => matchingOrNot (pairOrNot same p)) record x y hr.right).elim
    (fun outside => outside.elim fun _ h => False.elim (h.left.right ⟨x, y⟩ (Or.inl rfl)
      (And.intro (listed x hy.left) (listed y hy.right.left))))
    (fun inside => inside.elim fun x' hx => hx.elim fun y' hy => hy.elim fun rest h =>
      have count := outsidePairsBound states chosen
        (fun z => (allStates z).elim fun i hi => lookupYieldsMember states i z hi)
        ((archiveStartAt_nodup_iff chosen).mpr chosenOnce) rest h.right.left.left
        (fun p hp both => h.right.left.right p hp (And.intro
          ((memberHasArchiveIndex chosen _ both.left).elim fun i hi =>
            listed _ (chosenAllowed i _ hi))
          ((memberHasArchiveIndex chosen _ both.right).elim fun i hi =>
            listed _ (chosenAllowed i _ hi))))
      h.right.right.left.elim fun record hw => Exists.intro x' (Exists.intro y'
        (And.intro (memberHasArchiveIndex starts x' h.left.left)
          (And.intro (memberHasArchiveIndex starts y' h.left.right)
            ((replayAmbiguityWithin_iff step cost eqB x' y' _).mpr (Exists.intro record
              (And.intro (Nat.le_trans (Nat.le_of_eq hw.left)
                (Nat.succ_le_succ (Nat.le_sub_of_add_le count))) hw.right)))))))

/-- Let `chosen` list `k` different allowed starts of a system with `n` listed states. If some
    record replays from two allowed starts with different costs, then some record of length at most
    `1 + n(n-1)/2 - k(k-1)/2` does, possibly from two other allowed starts. For the given two
    starts the bound can fail: the two starts of `archive_triple_shortest_ambiguity` need length 3,
    while the bound for three allowed starts among three states is 1. Only equality of states needs
    a test. There may be infinitely many actions, and the comparison of readings is arbitrary. The
    chosen starts must be listed without repetition, since a repeated start would be counted in `k`
    but adds no new pair. -/
theorem allowed_ambiguity_within_start_cutoff (eqS : S → S → Bool)
    (stateSound : ∀ x y, Iff (Eq (eqS x y) Bool.true) (Eq x y)) (starts chosen states : List S)
    (allStates : ∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x)))
    (chosenAllowed : ∀ i x, Eq (archiveStartAt chosen i) (Option.some x) →
      Exists (fun j => Eq (archiveStartAt starts j) (Option.some x)))
    (chosenOnce : ∀ i j x, Eq (archiveStartAt chosen i) (Option.some x) →
      Eq (archiveStartAt chosen j) (Option.some x) → Eq i j) {h : Nat}
    (found : allowedReplayAmbiguityWithin step cost eqB
      (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x))) h) :
    allowedReplayAmbiguityWithin step cost eqB
      (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
      ((archiveStatePairBudget states.length).sub (archiveStatePairBudget chosen.length)).succ :=
  withinStartCutoff step cost eqB (fun x y =>
    (Bool.rec (motive := fun t => Eq (eqS x y) t → Or (Eq x y) (Not (Eq x y)))
      (fun no => Or.inr (fun same => falseDoesNotEqualTrue
        (no.symm.trans ((stateSound x y).mpr same))))
      (fun yes => Or.inl ((stateSound x y).mp yes)) (eqS x y)) rfl)
    starts chosen states allStates chosenAllowed chosenOnce found

/-- Let `chosen` list `k` different allowed starts of a system with `n` listed states. An exact
    decoder exists if and only if one is correct on all records of length at most
    `1 + n(n-1)/2 - k(k-1)/2`. There may be infinitely many actions, the comparison of readings is
    arbitrary, and no test for equality of states is needed. -/
theorem exact_archive_decoder_iff_through_start_cutoff (starts chosen states : List S)
    (allStates : ∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x)))
    (chosenAllowed : ∀ i x, Eq (archiveStartAt chosen i) (Option.some x) →
      Exists (fun j => Eq (archiveStartAt starts j) (Option.some x)))
    (chosenOnce : ∀ i j x, Eq (archiveStartAt chosen i) (Option.some x) →
      Eq (archiveStartAt chosen j) (Option.some x) → Eq i j) :
    Iff (HasExactArchiveDecoder step cost eqB starts)
      (HasArchiveDecoderThrough step cost eqB starts ((archiveStatePairBudget states.length).sub
        (archiveStatePairBudget chosen.length)).succ Nat.zero) :=
  have all (x : S) : List.Mem x states := (archiveStartAt_mem_iff x states).mpr (allStates x)
  -- the goal is a contradiction, so equality of the finitely many states may count as decided
  exact_archive_decoder_iff_through step cost eqB starts (fun none _ found =>
    refuteAll (P := fun x => ∀ y, List.Mem y states → Or (Eq x y) (Not (Eq x y)))
      (fun _ => refuteAll (fun _ no => no (Or.inr (fun same => no (Or.inl same)))) states) states
      (fun same => none (withinStartCutoff step cost eqB (fun x y => same x (all x) y (all y))
        starts chosen states allStates chosenAllowed chosenOnce found)))

/-- Let `chosen` list `k` different allowed starts of a system with `n` listed states and finitely
    many actions. Either an exact decoder exists, or two runs from allowed starts have the same
    record and different costs. In the second case the record can be taken shortest, and its length
    `L` satisfies `1 ≤ L ≤ 1 + n(n-1)/2 - k(k-1)/2`. -/
theorem exact_archive_decoder_or_ambiguity_within_start_cutoff (eqS : S → S → Bool)
    (stateSound : ∀ x y, Iff (Eq (eqS x y) Bool.true) (Eq x y))
    (readingSound : ∀ x y, Iff (Eq (eqB x y) Bool.true) (Eq x y))
    (actions : List A) (starts chosen states : List S)
    (allActions : ∀ a, Exists (fun i => Eq (archiveStartAt actions i) (Option.some a)))
    (allStates : ∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x)))
    (chosenAllowed : ∀ i x, Eq (archiveStartAt chosen i) (Option.some x) →
      Exists (fun j => Eq (archiveStartAt starts j) (Option.some x)))
    (chosenOnce : ∀ i j x, Eq (archiveStartAt chosen i) (Option.some x) →
      Eq (archiveStartAt chosen j) (Option.some x) → Eq i j) :
    Or (HasExactArchiveDecoder step cost eqB starts)
      (Exists (fun hit : ArchiveMismatch A B =>
        And (archiveMismatchReplays step cost eqB starts hit)
          (And (Nat.le Nat.one hit.archive.length)
            (And (Nat.le hit.archive.length ((archiveStatePairBudget states.length).sub
                (archiveStatePairBudget chosen.length)).succ)
              (Not (allowedReplayAmbiguityWithin step cost eqB
                (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
                hit.archive.length.pred)))))) :=
  exact_archive_decoder_or_ambiguity_through step cost eqB eqS stateSound readingSound actions
    starts states allActions allStates (fun _ found =>
      allowed_ambiguity_within_start_cutoff step cost eqB eqS stateSound starts chosen states
        allStates chosenAllowed chosenOnce found)

end Cutoff

end Omega.Computability
