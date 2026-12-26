/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchiveClockUniformRadius
import all OmegaMath.Computability.ArchiveClockUniformRadius
import all OmegaMath.Computability.ArchiveClockSearch

/-! Omega original.

When the accumulated cost of a deterministic run can be recovered from its
record of actions and readings, exactly or up to a fixed error.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability
open Omega
universe u v w
variable {S : Type u} {A : Type v} {B : Type w}
variable (step : S → A → Option (PProd S B)) (cost : S → A → Int) (eqB : B → B → Bool)

/-! ### Estimates on a restricted family of records -/

/-- One function of the record has error at most `r` on every admitted record. -/
def HasArchiveDecoderOn (within : List (PProd A B) → Prop) (starts : List S) (r : Nat) : Prop :=
  Exists (fun d : List (PProd A B) → Int =>
    ∀ record, within record → archiveEstimateFits step cost eqB starts record (d record) r)

/-- One function of the record has error at most `r` on every run of length at most `h`. -/
def HasArchiveDecoderThrough (starts : List S) (h r : Nat) : Prop :=
  HasArchiveDecoderOn step cost eqB (fun record => Nat.le record.length h) starts r

/-- For any family of records, one integer estimate has error at most `r` on it if and only if
    two runs with the same admitted record have costs differing by at most `2r`. -/
theorem archive_decoder_on_iff (within : List (PProd A B) → Prop) (starts : List S) (r : Nat) :
    Iff (HasArchiveDecoderOn step cost eqB within starts r)
      (ForArchiveStartPairs starts (fun x y => ∀ record, within record → ∀ a b,
        Eq (replayArchiveClock step cost eqB record x) (Option.some a) →
        Eq (replayArchiveClock step cost eqB record y) (Option.some b) →
        (a.sub b).le (Int.ofNat (r.add r)))) :=
  let t := Int.ofNat r
  Iff.intro
    (fun decoder => decoder.elim fun _ fits i j x y hx hy record inside a b ha hb =>
      let fa := fits record inside a (Exists.intro i (Exists.intro x (And.intro hx ha)))
      let fb := fits record inside b (Exists.intro j (Exists.intro y (And.intro hy hb)))
      (twice a b t).mpr (Int.le_trans fa.left (Int.add_le_add_right fb.right t)))
    (fun pairs =>
      let extrema := archiveReplayExtrema step cost eqB starts
      let center := fun (o : Option (PProd Int Int)) =>
        (o.getD (PProd.mk Int.zero Int.zero)).fst.add t
      Exists.intro (fun record => center (extrema record)) (fun record inside =>
        (Option.casesOn (motive := fun o => Eq (extrema record) o →
            archiveEstimateFits step cost eqB starts record (center o) r) (extrema record)
          (fun none c possible =>
            False.elim (archiveReplayExtrema_none step cost eqB starts record none c possible))
          (fun bounds found c possible =>
            let extreme := archiveReplayExtrema_correct step cost eqB starts record bounds found
            let below := (extreme.right.right c possible).left
            possible.elim fun i atI => atI.elim fun x hx =>
            extreme.left.elim fun j atJ => atJ.elim fun y hy =>
            And.intro
              ((twice c bounds.fst t).mp
                (pairs i j x y hx.left hy.left record inside c bounds.fst hx.right hy.right))
              (Int.add_le_add_right below t))) rfl))

/-- One integer estimate has error at most `r` on all runs of length at most `h` if and only if
    two such runs with the same record have costs differing by at most `2r`. -/
theorem archive_decoder_through_iff (starts : List S) (h r : Nat) :
    Iff (HasArchiveDecoderThrough step cost eqB starts h r)
      (ForArchiveStartPairs starts (fun x y => ∀ record, Nat.le record.length h → ∀ a b,
        Eq (replayArchiveClock step cost eqB record x) (Option.some a) →
        Eq (replayArchiveClock step cost eqB record y) (Option.some b) →
        (a.sub b).le (Int.ofNat (r.add r)))) :=
  archive_decoder_on_iff step cost eqB (fun record => Nat.le record.length h) starts r

/-! ### Exact recovery -/

/-- One function of the record returns the accumulated cost of every run. -/
def HasExactArchiveDecoder (starts : List S) : Prop :=
  Exists (fun d : List (PProd A B) → Int => ∀ record total,
    archivePossibleCost step cost eqB starts record total → Eq (d record) total)

/-- An exact decoder exists if and only if two runs with the same record have equal cost. -/
theorem exact_archive_decoder_iff (starts : List S) :
    Iff (HasExactArchiveDecoder step cost eqB starts)
      (ForArchiveStartPairs starts (fun x y => ∀ record a b,
        Eq (replayArchiveClock step cost eqB record x) (Option.some a) →
        Eq (replayArchiveClock step cost eqB record y) (Option.some b) → Eq a b)) :=
  Iff.intro
    (fun decoder => decoder.elim fun _ exact i j x y hx hy record a b ha hb =>
      (exact record a (Exists.intro i (Exists.intro x (And.intro hx ha)))).symm.trans
        (exact record b (Exists.intro j (Exists.intro y (And.intro hy hb)))))
    (fun agree =>
      let extrema := archiveReplayExtrema step cost eqB starts
      let first := fun (o : Option (PProd Int Int)) => (o.getD (PProd.mk Int.zero Int.zero)).fst
      Exists.intro (fun record => first (extrema record)) (fun record total possible =>
        (Option.casesOn (motive := fun o => Eq (extrema record) o → Eq (first o) total)
          (extrema record)
          (fun none =>
            False.elim (archiveReplayExtrema_none step cost eqB starts record none total possible))
          (fun bounds found =>
            (archiveReplayExtrema_correct step cost eqB starts record bounds found).left.elim
              fun i atI => atI.elim fun x hx => possible.elim fun j atJ => atJ.elim fun y hy =>
              agree i j x y hx.left hy.left record bounds.fst total hx.right hy.right)) rfl))

/-- Two runs from allowed starts with the same record end in the states `p` and `q`. -/
def ArchivePairReachable (starts : List S) (p q : S) : Prop :=
  Exists (fun i => Exists (fun j => Exists (fun x => Exists (fun y =>
    And (Eq (archiveStartAt starts i) (Option.some x))
      (And (Eq (archiveStartAt starts j) (Option.some y))
        (Exists (fun record : List (PProd A B) => Exists (fun a => Exists (fun b =>
          And (archiveEnds step cost record x p a)
            (archiveEnds step cost record y q b))))))))))

/-- At every synchronously reachable pair, an action legal on both sides with equal readings
    has equal cost on both sides. -/
def ReachableEdgesHaveEqualCost (starts : List S) : Prop :=
  ∀ p q, ArchivePairReachable step cost starts p q → ∀ action nextP nextQ,
    Eq (step p action) (Option.some nextP) → Eq (step q action) (Option.some nextQ) →
    Eq nextP.snd nextQ.snd → Eq (cost p action) (cost q action)

private theorem stepWithReading {p : S} {action : A} {next : PProd S B} {reading : B}
    (legal : Eq (step p action) (Option.some next)) (same : Eq next.snd reading) :
    Eq (step p action) (Option.some ⟨next.fst, reading⟩) :=
  Eq.subst (motive := fun r => Eq (step p action) (Option.some ⟨next.fst, r⟩)) same legal

/-- A pair of legal steps with one action and equal readings extends synchronous reachability. -/
theorem archivePairReachable_step {starts : List S} {p q : S} {action : A} {nextP nextQ : PProd S B}
    (reached : ArchivePairReachable step cost starts p q)
    (stepP : Eq (step p action) (Option.some nextP))
    (stepQ : Eq (step q action) (Option.some nextQ)) (same : Eq nextP.snd nextQ.snd) :
    ArchivePairReachable step cost starts nextP.fst nextQ.fst :=
  reached.elim fun i hi => hi.elim fun j hj => hj.elim fun x hx => hx.elim fun y both =>
  both.right.right.elim fun record hr => hr.elim fun a ha => ha.elim fun b runs =>
  let last : List (PProd A B) := List.cons ⟨action, nextQ.snd⟩ List.nil
  Exists.intro i (Exists.intro j (Exists.intro x (Exists.intro y
    (And.intro both.left (And.intro both.right.left
      (Exists.intro (record.append last) (Exists.intro (a.add (cost p action))
        (Exists.intro (b.add (cost q action)) (And.intro
          (archiveEnds_append step cost record last x p nextP.fst a (cost p action) runs.left
            (archiveEnds_single step cost p nextP.fst action nextQ.snd
              (stepWithReading step stepP same)))
          (archiveEnds_append step cost record last y q nextQ.fst b (cost q action) runs.right
            (archiveEnds_single step cost q nextQ.fst action nextQ.snd stepQ)))))))))))

/-- Every pair of allowed starts is synchronously reachable. -/
theorem archivePairReachable_start {starts : List S} {i j : Nat} {x y : S}
    (hx : Eq (archiveStartAt starts i) (Option.some x))
    (hy : Eq (archiveStartAt starts j) (Option.some y)) :
    ArchivePairReachable step cost starts x y :=
  Exists.intro i (Exists.intro j (Exists.intro x (Exists.intro y (And.intro hx (And.intro hy
    (Exists.intro List.nil (Exists.intro Int.zero (Exists.intro Int.zero
      (And.intro (And.intro rfl rfl) (And.intro rfl rfl))))))))))

/-- Two runs with the same record always have equal cost if and only if, at every synchronously
    reachable pair, equal action and reading force equal step cost. -/
theorem archive_agreement_iff_reachable_edges
    (readingSound : ∀ x y, Iff (Eq (eqB x y) Bool.true) (Eq x y)) (starts : List S) :
    Iff (ForArchiveStartPairs starts (fun x y => ∀ record a b,
        Eq (replayArchiveClock step cost eqB record x) (Option.some a) →
        Eq (replayArchiveClock step cost eqB record y) (Option.some b) → Eq a b))
      (ReachableEdgesHaveEqualCost step cost starts) :=
  let clock := fun record x total => replayArchiveClock_correct_iff step cost eqB readingSound
    record x total
  Iff.intro
    (fun agree p q reached action nextP nextQ stepP stepQ same =>
      reached.elim fun i hi => hi.elim fun j hj => hj.elim fun x hx => hx.elim fun y both =>
      both.right.right.elim fun record hr => hr.elim fun a ha => ha.elim fun b runs =>
      let last : List (PProd A B) := List.cons ⟨action, nextQ.snd⟩ List.nil
      have before : Eq a b := agree i j x y both.left both.right.left record a b
        ((clock record x a).mpr (archiveEnds_to_archiveHasClock step cost record x p a runs.left))
        ((clock record y b).mpr (archiveEnds_to_archiveHasClock step cost record y q b runs.right))
      have leftRun := archiveEnds_append step cost record last x p nextP.fst a (cost p action)
        runs.left (archiveEnds_single step cost p nextP.fst action nextQ.snd
          (stepWithReading step stepP same))
      have rightRun := archiveEnds_append step cost record last y q nextQ.fst b (cost q action)
        runs.right (archiveEnds_single step cost q nextQ.fst action nextQ.snd stepQ)
      have after : Eq (a.add (cost p action)) (b.add (cost q action)) :=
        agree i j x y both.left both.right.left (record.append last) _ _
          ((clock _ x _).mpr (archiveEnds_to_archiveHasClock step cost _ x nextP.fst _ leftRun))
          ((clock _ y _).mpr (archiveEnds_to_archiveHasClock step cost _ y nextQ.fst _ rightRun))
      Int.add_left_cancel (after.trans
        (congrArg (fun total : Int => total.add (cost q action)) before.symm)))
    (fun edges _ _ x y hx hy record a b ha hb =>
      archiveClocks_agree_of_synchronizedClosure step cost
        (ArchivePairReachable step cost starts)
        (fun p q action nextP nextQ reached stepP stepQ same =>
          And.intro (edges p q reached action nextP nextQ stepP stepQ same)
            (archivePairReachable_step step cost reached stepP stepQ same))
        record x y a b (archivePairReachable_start step cost hx hy)
        ((clock record x a).mp ha) ((clock record y b).mp hb))

/-- An exact decoder exists if and only if, at every synchronously reachable pair, equal action
    and reading force equal step cost. -/
theorem exact_archive_decoder_iff_reachable_edges
    (readingSound : ∀ x y, Iff (Eq (eqB x y) Bool.true) (Eq x y)) (starts : List S) :
    Iff (HasExactArchiveDecoder step cost eqB starts)
      (ReachableEdgesHaveEqualCost step cost starts) :=
  let agreement := archive_agreement_iff_reachable_edges step cost eqB readingSound starts
  Iff.intro
    (fun decoder => agreement.mp ((exact_archive_decoder_iff step cost eqB starts).mp decoder))
    (fun edges => (exact_archive_decoder_iff step cost eqB starts).mpr (agreement.mpr edges))

/-! ### Short counterexamples -/

/-- Equality of integers computed from their canonical forms. -/
def sameArchiveCost (a b : Int) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun m => Int.rec (motive := fun _ => Bool) (Nat.beq m) (fun _ => Bool.false) b)
    (fun m => Int.rec (motive := fun _ => Bool) (fun _ => Bool.false) (Nat.beq m) b) a

private theorem sameArchiveCost_self (a : Int) : Eq (sameArchiveCost a a) Bool.true :=
  Int.rec (motive := fun a => Eq (sameArchiveCost a a) Bool.true)
    Nat.beq_refl Nat.beq_refl a

/-- The computed test holds exactly for equal integers. -/
theorem sameArchiveCost_iff (a b : Int) : Iff (Eq (sameArchiveCost a b) Bool.true) (Eq a b) :=
  Iff.intro
    (Int.rec (motive := fun a => Eq (sameArchiveCost a b) Bool.true → Eq a b)
      (fun m => Int.rec (motive := fun b => Eq (sameArchiveCost (Int.ofNat m) b) Bool.true →
          Eq (Int.ofNat m) b)
        (fun _ same => congrArg Int.ofNat (Nat.eq_of_beq_eq_true same))
        (fun _ wrong => False.elim (falseDoesNotEqualTrue wrong)) b)
      (fun m => Int.rec (motive := fun b => Eq (sameArchiveCost (Int.negSucc m) b) Bool.true →
          Eq (Int.negSucc m) b)
        (fun _ wrong => False.elim (falseDoesNotEqualTrue wrong))
        (fun _ same => congrArg Int.negSucc (Nat.eq_of_beq_eq_true same)) b) a)
    (fun same => Eq.subst (motive := fun b => Eq (sameArchiveCost a b) Bool.true) same
      (sameArchiveCost_self a))

/-- Twice the number of unordered pairs of distinct indices below `n` is `n(n-1)`. -/
theorem archiveStatePairBudget_twice (n : Nat) :
    Eq ((archiveStatePairBudget n).add (archiveStatePairBudget n)) (n.mul n.pred) :=
  doubledPairBudget n

/-- `2L ≤ n(n-1)` holds exactly when `L` is at most the number of unordered pairs of distinct
    indices below `n`. -/
theorem double_le_pairs_iff (l n : Nat) :
    Iff (Nat.le (l.add l) (n.mul n.pred)) (Nat.le l (archiveStatePairBudget n)) :=
  let b := archiveStatePairBudget n
  Iff.intro
    (fun h => (Omega.Arithmetic.le_or_lt l b).elim (fun fits => fits) (fun over =>
      have more : Nat.lt (b.add b) (l.add l) :=
        Eq.subst (motive := fun m => Nat.le m (l.add l)) (Nat.succ_add b b)
          (Nat.add_le_add over (Nat.le_of_lt over))
      False.elim (Nat.not_le_of_lt more (Eq.subst (motive := Nat.le (l.add l))
        (archiveStatePairBudget_twice n).symm h))))
    (fun h => Eq.subst (motive := Nat.le (l.add l)) (archiveStatePairBudget_twice n)
      (Nat.add_le_add h h))

/-- For a system with finitely many states and actions, either an exact decoder exists, or two
    runs from allowed starts have the same record and different costs. In the second case the
    record can be taken shortest, and its length `L` satisfies `1 ≤ L` and `2L ≤ n(n-1)`
    for `n` listed states. -/
theorem exact_archive_decoder_or_short_ambiguity (eqS : S → S → Bool)
    (stateSound : ∀ x y, Iff (Eq (eqS x y) Bool.true) (Eq x y))
    (readingSound : ∀ x y, Iff (Eq (eqB x y) Bool.true) (Eq x y))
    (actions : List A) (starts states : List S)
    (allActions : ∀ a, Exists (fun i => Eq (archiveStartAt actions i) (Option.some a)))
    (allStates : ∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x))) :
    Or (HasExactArchiveDecoder step cost eqB starts)
      (Exists (fun hit : ArchiveMismatch A B =>
        And (archiveMismatchReplays step cost eqB starts hit)
          (And (Nat.le Nat.one hit.archive.length)
            (And (Nat.le (hit.archive.length.add hit.archive.length)
                (states.length.mul states.length.pred))
              (Not (allowedReplayAmbiguityWithin step cost eqB
                (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
                hit.archive.length.pred)))))) :=
  let budget := archiveStatePairBudget states.length
  let search := searchArchiveClock eqS eqB sameArchiveCost step cost actions starts budget
  (ArchiveSearchResult.casesOn (motive := fun result => Eq search result → Or
      (HasExactArchiveDecoder step cost eqB starts)
      (Exists (fun hit : ArchiveMismatch A B =>
        And (archiveMismatchReplays step cost eqB starts hit)
          (And (Nat.le Nat.one hit.archive.length)
            (And (Nat.le (hit.archive.length.add hit.archive.length)
                (states.length.mul states.length.pred))
              (Not (allowedReplayAmbiguityWithin step cost eqB
                (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
                hit.archive.length.pred)))))))
    search
    (fun drained => Or.inl ((exact_archive_decoder_iff step cost eqB starts).mpr
      (fun i j x y hx hy record a b ha hb =>
        searchArchiveClock_exhausted_replay_agreement eqS stateSound eqB readingSound
          sameArchiveCost sameArchiveCost_iff step cost actions starts budget allActions drained
          record i j x y a b hx hy ha hb)))
    (fun hit found =>
      let bounds := searchArchiveClock_length_bounds eqS eqB sameArchiveCost step cost actions
        starts budget hit found
      Or.inr (Exists.intro hit (And.intro
        (searchArchiveClock_sound eqS eqB readingSound sameArchiveCost sameArchiveCost_iff step
          cost actions starts budget hit found)
        (And.intro bounds.left (And.intro
          ((double_le_pairs_iff hit.archive.length states.length).mpr bounds.right)
          (searchArchiveClock_shortest eqS stateSound eqB readingSound sameArchiveCost
            sameArchiveCost_iff step cost actions starts budget allActions hit found))))))
    (fun unfinished => False.elim (searchArchiveClock_decidesWithinPairBudget eqS stateSound eqB
      sameArchiveCost step cost actions starts states budget allStates (Nat.le_refl budget)
      unfinished))) rfl

/-- An exact decoder and two runs with the same record and different costs exclude each other. -/
theorem exact_archive_decoder_excludes_ambiguity (starts : List S)
    (decoder : HasExactArchiveDecoder step cost eqB starts) (hit : ArchiveMismatch A B) :
    Not (archiveMismatchReplays step cost eqB starts hit) :=
  fun replays => replays.elim fun x hx => hx.elim fun y hy => hy.elim fun a ha => ha.elim fun b h =>
    h.right.right.right.right ((exact_archive_decoder_iff step cost eqB starts).mp decoder
      hit.leftStart hit.rightStart x y h.left h.right.left hit.archive a b
      h.right.right.left h.right.right.right.left)

/-- For a system with `n` listed states and finitely many actions, exact recovery is equivalent to
    equal cost of runs with equal records and to equal step cost at every synchronously reachable
    pair. If no exact decoder exists, two runs of common length at most `n(n-1)/2` have the same
    record and different costs. -/
theorem archive_clock_recovery (eqS : S → S → Bool)
    (stateSound : ∀ x y, Iff (Eq (eqS x y) Bool.true) (Eq x y))
    (readingSound : ∀ x y, Iff (Eq (eqB x y) Bool.true) (Eq x y))
    (actions : List A) (starts states : List S)
    (allActions : ∀ a, Exists (fun i => Eq (archiveStartAt actions i) (Option.some a)))
    (allStates : ∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x))) :
    And (Iff (HasExactArchiveDecoder step cost eqB starts)
        (ForArchiveStartPairs starts (fun x y => ∀ record a b,
          Eq (replayArchiveClock step cost eqB record x) (Option.some a) →
          Eq (replayArchiveClock step cost eqB record y) (Option.some b) → Eq a b)))
      (And (Iff (HasExactArchiveDecoder step cost eqB starts)
          (ReachableEdgesHaveEqualCost step cost starts))
        (Iff (Not (HasExactArchiveDecoder step cost eqB starts))
          (Exists (fun hit : ArchiveMismatch A B =>
            And (archiveMismatchReplays step cost eqB starts hit)
              (Nat.le (hit.archive.length.add hit.archive.length)
                (states.length.mul states.length.pred)))))) :=
  And.intro (exact_archive_decoder_iff step cost eqB starts)
    (And.intro (exact_archive_decoder_iff_reachable_edges step cost eqB readingSound starts)
      (Iff.intro
        (fun missing => (exact_archive_decoder_or_short_ambiguity step cost eqB eqS stateSound
          readingSound actions starts states allActions allStates).elim
          (fun decoder => False.elim (missing decoder))
          (fun short => short.elim fun hit h =>
            Exists.intro hit (And.intro h.left h.right.right.left)))
        (fun short decoder => short.elim fun hit h =>
          exact_archive_decoder_excludes_ambiguity step cost eqB starts decoder hit h.left)))

private theorem halfWithinSquare (l n : Nat) (h : Nat.le (l.add l) (n.mul n.pred)) :
    Nat.le l (n.mul n) :=
  Nat.le_trans (Nat.le_add_right l l) (Nat.le_trans h (Nat.mul_le_mul_left n (Nat.pred_le n)))

/-- If no exact decoder exists for a system with `n` listed states and finitely many actions, two
    runs of common length at most `n²` have the same record and different costs. -/
theorem no_exact_archive_decoder_gives_square_witness (eqS : S → S → Bool)
    (stateSound : ∀ x y, Iff (Eq (eqS x y) Bool.true) (Eq x y))
    (readingSound : ∀ x y, Iff (Eq (eqB x y) Bool.true) (Eq x y))
    (actions : List A) (starts states : List S)
    (allActions : ∀ a, Exists (fun i => Eq (archiveStartAt actions i) (Option.some a)))
    (allStates : ∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x)))
    (missing : Not (HasExactArchiveDecoder step cost eqB starts)) :
    Exists (fun hit : ArchiveMismatch A B =>
      And (archiveMismatchReplays step cost eqB starts hit)
        (Nat.le hit.archive.length (states.length.mul states.length))) :=
  ((archive_clock_recovery step cost eqB eqS stateSound readingSound actions starts states
    allActions allStates).right.right.mp missing).elim fun hit h =>
      Exists.intro hit (And.intro h.left (halfWithinSquare _ _ h.right))

/-! ### When the estimate of a single record exists -/

/-- The computation returns an estimate for a record if and only if some run from an allowed
    start has that record. -/
theorem approximateArchiveClock_some_iff (starts : List S) (record : List (PProd A B)) :
    Iff (Exists (fun answer =>
        Eq (approximateArchiveClock step cost eqB starts record) (Option.some answer)))
      (Exists (fun total => archivePossibleCost step cost eqB starts record total)) :=
  let answer := fun (bounds : PProd Int Int) =>
    let r := minimumArchiveRadius bounds.fst bounds.snd
    PProd.mk (bounds.fst.add (Int.ofNat r)) r
  let P := Exists (fun total => archivePossibleCost step cost eqB starts record total)
  (Option.casesOn (motive := fun o => Eq (archiveReplayExtrema step cost eqB starts record) o →
      Iff (Exists (fun value => Eq (Option.map answer o) (Option.some value))) P)
    (archiveReplayExtrema step cost eqB starts record)
    (fun none => Iff.intro
      (fun h => h.elim fun value impossible => False.elim (noReplayAtMissingStart value impossible))
      (fun h => h.elim fun total possible => False.elim
        (archiveReplayExtrema_none step cost eqB starts record none total possible)))
    (fun bounds found => Iff.intro
      (fun _ => Exists.intro bounds.fst
        (archiveReplayExtrema_correct step cost eqB starts record bounds found).left)
      (fun _ => Exists.intro (answer bounds) rfl))) rfl

/-- The computation returns no estimate for a record if and only if no run from an allowed start
    has that record. -/
theorem approximateArchiveClock_none_iff (starts : List S) (record : List (PProd A B)) :
    Iff (Eq (approximateArchiveClock step cost eqB starts record) Option.none)
      (∀ total, Not (archivePossibleCost step cost eqB starts record total)) :=
  Iff.intro (approximateArchiveClock_none step cost eqB starts record)
    (fun absent =>
      (Option.casesOn (motive := fun o =>
          Eq (approximateArchiveClock step cost eqB starts record) o → Eq o Option.none)
        (approximateArchiveClock step cost eqB starts record)
        (fun _ => rfl)
        (fun value found => ((approximateArchiveClock_some_iff step cost eqB starts record).mp
          (Exists.intro value found)).elim fun total possible =>
            False.elim (absent total possible))) rfl)

end Omega.Computability
