module
prelude
public import OmegaMath.Computability.ArchiveClockWeightedWalk
public import OmegaMath.Computability.ArchiveClockFiniteWalk

/-! Omega original.

Terminal-state replay and verification of nonzero closed archive walks.
-/

public section

namespace Omega.Computability
open Omega

universe u v w
variable {S : Type u} {A : Type v} {R : Type w}
variable (step : S → A → Option (PProd S R)) (cost : S → A → Int)
variable (sameReading : R → R → Bool)

private noncomputable def addArrivalCost (base : Int) (tail : PProd S Int) : PProd S Int :=
  PProd.mk tail.fst (base.add tail.snd)

private noncomputable def continueArrival (base : Int) (observed : Bool) (tail : Option (PProd S Int)) :=
  Bool.rec (motive := fun _ => Option (PProd S Int)) .none (Option.map (addArrivalCost base) tail) observed

private noncomputable def advanceArrival (expected : R) (base : Int) (tail : S → Option (PProd S Int))
    (choice : Option (PProd S R)) : Option (PProd S Int) :=
  Option.casesOn (motive := fun _ => Option (PProd S Int)) choice .none
    (fun next => continueArrival base (sameReading next.snd expected) (tail next.fst))

/-- Replay a recorded archive and return its terminal state and total cost. -/
public noncomputable def replayArchiveArrival (archive : List (PProd A R)) (start : S) : Option (PProd S Int) :=
  List.rec (motive := fun _ => S → Option (PProd S Int)) (fun x => .some ⟨x, Int.zero⟩)
    (fun entry _ tail x => advanceArrival sameReading entry.snd (cost x entry.fst) tail (step x entry.fst))
    archive start

private theorem absentArrival {T : Type u} (value : T) (no : Eq (Option.none : Option T) (.some value)) : False :=
  Eq.subst (motive := fun o : Option T => Option.casesOn (motive := fun _ => Prop) o True (fun _ => False))
    no True.intro

private theorem mapArrival_iff (base : Int) (suffix : Option (PProd S Int)) (finish : S) (total : Int) :
    Iff (Eq (Option.map (addArrivalCost base) suffix) (.some ⟨finish, total⟩))
      (Exists (fun rest => And (Eq suffix (.some ⟨finish, rest⟩)) (Eq total (base.add rest)))) :=
  let output (tail : Option (PProd S Int)) := Eq (Option.map (addArrivalCost base) tail) (.some ⟨finish, total⟩)
  let existsTotal (tail : Option (PProd S Int)) :=
    Exists (fun rest => And (Eq tail (.some ⟨finish, rest⟩)) (Eq total (base.add rest)))
  Option.casesOn (motive := fun tail => Iff (output tail) (existsTotal tail)) suffix
    (Iff.intro (fun no => False.elim (absentArrival _ no))
      (fun received => received.elim fun _ event => False.elim (absentArrival _ event.left)))
    (fun arrived => Iff.intro
      (fun came =>
        have outputs := congrArg (fun (o : Option (PProd S Int)) => o.getD ⟨finish, total⟩) came
        have arrive := congrArg PProd.fst outputs
        have cost := congrArg PProd.snd outputs
        Exists.intro arrived.snd (And.intro (congrArg Option.some (Eq.map₂ PProd.mk arrive rfl)) cost.symm))
      (fun received => received.elim fun _ event =>
        (congrArg (Option.map (addArrivalCost base)) event.left).trans
          (congrArg (fun t => Option.some (PProd.mk finish t)) event.right.symm)))

private theorem continueArrival_iff
    (correct : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (expected actual : R) (base : Int) (tail : Option (PProd S Int)) (finish : S) (total : Int) :
    Iff (Eq (continueArrival base (sameReading actual expected) tail) (.some ⟨finish, total⟩))
      (And (Eq actual expected)
        (Exists (fun rest => And (Eq tail (.some ⟨finish, rest⟩)) (Eq total (base.add rest))))) :=
  let output b := Eq (continueArrival base b tail) (.some ⟨finish, total⟩)
  let success := And (Eq actual expected)
    (Exists (fun rest => And (Eq tail (.some ⟨finish, rest⟩)) (Eq total (base.add rest))))
  Bool.rec (motive := fun bit => Eq (sameReading actual expected) bit → Iff (output bit) success)
    (fun skipped => Iff.intro (fun no => False.elim (absentArrival _ no))
      (fun h => False.elim (Eq.subst (motive := Bool.rec (motive := fun _ => Prop) True False)
        (skipped.symm.trans ((correct actual expected).mpr h.left)) True.intro)))
    (fun matched => Iff.intro (fun ran => And.intro ((correct actual expected).mp matched)
      ((mapArrival_iff base tail finish total).mp ran))
      (fun ran => (mapArrival_iff base tail finish total).mpr ran.right))
    (sameReading actual expected) rfl

private theorem advanceArrival_iff
    (correct : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (expected : R) (base : Int) (tail : S → Option (PProd S Int))
    (choice : Option (PProd S R)) (finish : S) (total : Int) :
    Iff (Eq (advanceArrival sameReading expected base tail choice) (.some ⟨finish, total⟩))
      (Exists (fun next : PProd S R => And (Eq choice (.some next)) (And (Eq next.snd expected)
        (Exists (fun rest => And (Eq (tail next.fst) (.some ⟨finish, rest⟩)) (Eq total (base.add rest))))))) :=
  let possible (next : PProd S R) := And (Eq next.snd expected)
    (Exists (fun rest => And (Eq (tail next.fst) (.some ⟨finish, rest⟩)) (Eq total (base.add rest))))
  Option.casesOn (motive := fun choice => Iff (Eq (advanceArrival sameReading expected base tail choice)
      (.some ⟨finish, total⟩)) (Exists (fun next : PProd S R => And (Eq choice (.some next)) (possible next))))
    choice
    (Iff.intro (fun no => False.elim (absentArrival _ no))
      (fun event => event.elim fun _ recorded => False.elim (absentArrival _ recorded.left)))
    (fun next =>
      let law := continueArrival_iff sameReading correct expected next.snd base (tail next.fst) finish total
      Iff.intro (fun hit => Exists.intro next (And.intro rfl (law.mp hit)))
        (fun received => received.elim fun _ recorded =>
          have same := congrArg (fun (o : Option (PProd S R)) => o.getD next) recorded.left
          law.mpr (Eq.subst (motive := possible) same.symm recorded.right)))

theorem replayArchiveArrival_correct_iff (correct : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (archive : List (PProd A R)) (start finish : S) (total : Int) :
    Iff (Eq (replayArchiveArrival step cost sameReading archive start) (.some ⟨finish, total⟩))
      (archiveEnds step cost archive start finish total) :=
  List.rec (motive := fun record => ∀ start finish total,
      Iff (Eq (replayArchiveArrival step cost sameReading record start) (.some ⟨finish, total⟩))
        (archiveEnds step cost record start finish total))
    (fun start _ total => Iff.intro
      (fun hit =>
        have equal := congrArg (fun (o : Option (PProd S Int)) => o.getD ⟨start, total⟩) hit
        And.intro (congrArg PProd.fst equal) (congrArg PProd.snd equal).symm)
      (fun done => congrArg Option.some (Eq.map₂ PProd.mk done.left done.right.symm)))
    (fun entry tail ih origin finish total =>
      let law := advanceArrival_iff sameReading correct entry.snd (cost origin entry.fst)
        (replayArchiveArrival step cost sameReading tail) (step origin entry.fst) finish total
      Iff.intro
        (fun hit => (law.mp hit).elim fun next event => event.right.right.elim fun rest continued =>
          Exists.intro next (And.intro event.left (And.intro event.right.left
            (Exists.intro rest (And.intro ((ih next.fst finish rest).mp continued.left) continued.right)))))
        (fun evidence => evidence.elim fun next event => event.right.right.elim fun rest continued =>
          law.mpr (Exists.intro next (And.intro event.left (And.intro event.right.left
            (Exists.intro rest (And.intro ((ih next.fst finish rest).mpr continued.left) continued.right)))))))
    archive start finish total


private noncomputable def onArrival {T : Type u} {V : Type v} (x : Option T) (cont : T → Option V) : Option V :=
  Option.casesOn (motive := fun _ => Option V) x .none cont

private theorem onArrival_iff {T : Type u} {V : Type v} (x : Option T) (cont : T → Option V) (value : V) :
    Iff (Eq (onArrival x cont) (.some value))
      (Exists (fun w => And (Eq x (.some w)) (Eq (cont w) (.some value)))) :=
  Option.casesOn (motive := fun x => Iff (Eq (onArrival x cont) (.some value))
    (Exists (fun w => And (Eq x (.some w)) (Eq (cont w) (.some value))))) x
    (Iff.intro (fun no => False.elim (absentArrival value no))
      (fun some => some.elim fun actual hit => False.elim (absentArrival actual hit.left)))
    (fun actual => Iff.intro (fun hit => Exists.intro actual (And.intro rfl hit))
      (fun some => some.elim fun _ hit =>
        let eq := congrArg (fun (o : Option T) => o.getD actual) hit.left
        (congrArg cont eq).trans hit.right))

private noncomputable def pairArrival (record : List (PProd A R)) (start : PProd S S) :
    Option (PProd (PProd S S) Int) :=
  onArrival (replayArchiveArrival step cost sameReading record start.fst) (fun left =>
    onArrival (replayArchiveArrival step cost sameReading record start.snd) (fun right =>
      .some ⟨⟨left.fst, right.fst⟩, left.snd.sub right.snd⟩))

private theorem pairArrival_iff (correct : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (record : List (PProd A R)) (start finish : PProd S S) (gap : Int) :
    Iff (Eq (pairArrival step cost sameReading record start) (.some ⟨finish, gap⟩))
      (archiveWeightedWalk step cost record start finish gap) :=
  let leftRun := replayArchiveArrival step cost sameReading record start.fst
  let rightRun := replayArchiveArrival step cost sameReading record start.snd
  let difference (left right : PProd S Int) : PProd (PProd S S) Int :=
    ⟨⟨left.fst, right.fst⟩, left.snd.sub right.snd⟩
  let goal := PProd.mk finish gap
  let expose := onArrival_iff leftRun (fun left => onArrival rightRun (fun right => .some (difference left right))) goal
  Iff.intro
    (fun ran => (expose.mp ran).elim fun left leftHit =>
      ((onArrival_iff rightRun (fun right => .some (difference left right)) goal).mp leftHit.right).elim
        fun right rightHit =>
      let result := congrArg (fun (o : Option (PProd (PProd S S) Int)) => o.getD goal) rightHit.right
      have first := (replayArchiveArrival_correct_iff step cost sameReading correct record start.fst left.fst left.snd).mp leftHit.left
      have second := (replayArchiveArrival_correct_iff step cost sameReading correct record start.snd right.fst right.snd).mp rightHit.left
      have reached := congrArg PProd.fst result
      have l := Eq.subst (motive := fun e => archiveEnds step cost record start.fst e left.snd)
        (congrArg PProd.fst reached) first
      have r := Eq.subst (motive := fun e => archiveEnds step cost record start.snd e right.snd)
        (congrArg PProd.snd reached) second
      Exists.intro left.snd (Exists.intro right.snd (And.intro l (And.intro r (congrArg PProd.snd result)))))
    (fun run => run.elim fun left more => more.elim fun right facts =>
      let l := (replayArchiveArrival_correct_iff step cost sameReading correct record start.fst finish.fst left).mpr facts.left
      let r := (replayArchiveArrival_correct_iff step cost sameReading correct record start.snd finish.snd right).mpr facts.right.left
      let lArrival := PProd.mk finish.fst left
      let rArrival := PProd.mk finish.snd right
      have outputs := congrArg (fun value => Option.some (PProd.mk finish value)) facts.right.right
      expose.mpr (Exists.intro lArrival (And.intro l
        ((onArrival_iff rightRun (fun candidate => .some (difference lArrival candidate)) goal).mpr
          (Exists.intro rArrival (And.intro r outputs))))))

/-- Replay the reaching prefix and the candidate closed segment. A valid
    return yields the signed discrepancy of the segment alone. -/
noncomputable def archiveLassoDiscrepancy (samePair : PProd S S → PProd S S → Bool)
    (start : PProd S S) (initial segment : List (PProd A R)) : Option Int :=
  onArrival (pairArrival step cost sameReading initial start) (fun prefixRun =>
    onArrival (pairArrival step cost sameReading segment prefixRun.fst) (fun loopRun =>
      Bool.rec (motive := fun _ => Option Int) .none (.some loopRun.snd)
        (samePair loopRun.fst prefixRun.fst)))

private theorem closedGuard_iff (samePair : PProd S S → PProd S S → Bool)
    (sound : ∀ p q, Iff (Eq (samePair p q) Bool.true) (Eq p q))
    (actual target : PProd S S) (weight answer : Int) :
    Iff (Eq (Bool.rec (motive := fun _ => Option Int) .none (.some weight) (samePair actual target)) (.some answer))
      (And (Eq actual target) (Eq weight answer)) :=
  Bool.rec (motive := fun bit => Eq (samePair actual target) bit →
    Iff (Eq (Bool.rec (motive := fun _ => Option Int) .none (.some weight) bit) (.some answer))
      (And (Eq actual target) (Eq weight answer)))
    (fun rejected => Iff.intro (fun no => False.elim (absentArrival answer no))
      (fun accepted => False.elim (Eq.subst (motive := Bool.rec (motive := fun _ => Prop) True False)
        (rejected.symm.trans ((sound actual target).mpr accepted.left)) True.intro)))
    (fun accepted => Iff.intro (fun costs => And.intro ((sound actual target).mp accepted)
      (congrArg (fun o : Option Int => o.getD answer) costs)) (fun agree => congrArg Option.some agree.right))
    (samePair actual target) rfl

theorem archiveLassoDiscrepancy_correct_iff
    (correct : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (samePair : PProd S S → PProd S S → Bool)
    (pairSound : ∀ p q, Iff (Eq (samePair p q) Bool.true) (Eq p q))
    (start : PProd S S) (initial segment : List (PProd A R)) (weight : Int) :
    Iff (Eq (archiveLassoDiscrepancy step cost sameReading samePair start initial segment) (.some weight))
      (Exists (fun atPair => Exists (fun offset =>
        And (archiveWeightedWalk step cost initial start atPair offset)
          (archiveWeightedWalk step cost segment atPair atPair weight)))) :=
  let continueAt (arrived : PProd (PProd S S) Int) :=
    onArrival (pairArrival step cost sameReading segment arrived.fst) (fun returned =>
      Bool.rec (motive := fun _ => Option Int) .none (.some returned.snd) (samePair returned.fst arrived.fst))
  let forward := onArrival_iff (pairArrival step cost sameReading initial start) continueAt weight
  let backward (atPair : PProd S S) := onArrival_iff (pairArrival step cost sameReading segment atPair)
    (fun (returned : PProd (PProd S S) Int) =>
      Bool.rec (motive := fun _ => Option Int) .none (.some returned.snd) (samePair returned.fst atPair)) weight
  Iff.intro
    (fun result => (forward.mp result).elim fun arrived prefixRun =>
      ((backward arrived.fst).mp prefixRun.right).elim fun returned segmentRun =>
      let exact := (closedGuard_iff samePair pairSound returned.fst arrived.fst returned.snd weight).mp segmentRun.right
      let first := (pairArrival_iff step cost sameReading correct initial start arrived.fst arrived.snd).mp prefixRun.left
      let last := (pairArrival_iff step cost sameReading correct segment arrived.fst returned.fst returned.snd).mp segmentRun.left
      let loop := Eq.subst (motive := fun p => archiveWeightedWalk step cost segment arrived.fst p returned.snd)
        exact.left last
      Exists.intro arrived.fst (Exists.intro arrived.snd (And.intro first
        (Eq.subst (motive := archiveWeightedWalk step cost segment arrived.fst arrived.fst) exact.right loop))))
    (fun witness => witness.elim fun atPair rest => rest.elim fun offset trace =>
      let first := (pairArrival_iff step cost sameReading correct initial start atPair offset).mpr trace.left
      let last := (pairArrival_iff step cost sameReading correct segment atPair atPair weight).mpr trace.right
      let guard := (closedGuard_iff samePair pairSound atPair atPair weight weight).mpr (And.intro rfl rfl)
      forward.mpr (Exists.intro ⟨atPair, offset⟩ (And.intro first
        ((backward atPair).mpr (Exists.intro ⟨atPair, weight⟩ (And.intro last guard))))))


abbrev ArchiveLasso (A : Type v) (R : Type w) := PProd (List (PProd A R)) (List (PProd A R))

/-- Return the first confirmed nonzero closed-segment weight among the
    supplied prefix/segment candidates. -/
noncomputable def findNonzeroArchiveLasso (samePair : PProd S S → PProd S S → Bool)
    (isZero : Int → Bool) (start : PProd S S) (candidates : List (ArchiveLasso A R)) :
    Option (PProd (ArchiveLasso A R) Int) :=
  List.rec (motive := fun _ => Option (PProd (ArchiveLasso A R) Int)) .none
    (fun lasso _ later => Option.casesOn (motive := fun _ => Option (PProd (ArchiveLasso A R) Int))
      (archiveLassoDiscrepancy step cost sameReading samePair start lasso.fst lasso.snd) later
      (fun gap => Bool.rec (motive := fun _ => Option (PProd (ArchiveLasso A R) Int))
        (.some ⟨lasso, gap⟩) later (isZero gap))) candidates

private def LassoScanResult (samePair : PProd S S → PProd S S → Bool) (start : PProd S S)
    (candidates : List (ArchiveLasso A R)) (result : Option (PProd (ArchiveLasso A R) Int)) : Prop :=
  Option.casesOn (motive := fun _ => Prop) result
    (∀ index candidate gap, Eq (archiveStartAt candidates index) (.some candidate) →
      Eq (archiveLassoDiscrepancy step cost sameReading samePair start candidate.fst candidate.snd) (.some gap) →
      Eq gap Int.zero)
    (fun found => And (Exists (fun index => Eq (archiveStartAt candidates index) (.some found.fst)))
      (And (Eq (archiveLassoDiscrepancy step cost sameReading samePair start found.fst.fst found.fst.snd)
        (.some found.snd)) (Not (Eq found.snd Int.zero))))

private theorem preserveScanResult (samePair : PProd S S → PProd S S → Bool) (start : PProd S S)
    (head : ArchiveLasso A R) (tail : List (ArchiveLasso A R)) (result : Option (PProd (ArchiveLasso A R) Int))
    (first : ∀ gap, Eq (archiveLassoDiscrepancy step cost sameReading samePair start head.fst head.snd) (.some gap) →
      Eq gap Int.zero)
    (rest : LassoScanResult step cost sameReading samePair start tail result) :
    LassoScanResult step cost sameReading samePair start (List.cons head tail) result :=
  Option.casesOn (motive := fun result => LassoScanResult step cost sameReading samePair start tail result →
    LassoScanResult step cost sameReading samePair start (List.cons head tail) result) result
    (fun all index candidate gap selected hit =>
      Nat.rec (motive := fun i => Eq (archiveStartAt (.cons head tail) i) (.some candidate) → Eq gap Int.zero)
        (fun here =>
          have same := congrArg (fun (o : Option (ArchiveLasso A R)) => o.getD head) here
          let entry := fun v : ArchiveLasso A R => archiveLassoDiscrepancy step cost sameReading samePair start v.fst v.snd
          first gap ((congrArg entry same).trans hit))
        (fun i _ there => all i candidate gap there hit) index selected)
    (fun _ good => And.intro (good.left.elim fun i indexed => Exists.intro i.succ indexed) good.right) rest

private theorem findNonzeroArchiveLasso_spec (samePair : PProd S S → PProd S S → Bool)
    (isZero : Int → Bool) (zeroSound : ∀ gap, Iff (Eq (isZero gap) Bool.true) (Eq gap Int.zero))
    (start : PProd S S) (candidates : List (ArchiveLasso A R)) :
    LassoScanResult step cost sameReading samePair start candidates
      (findNonzeroArchiveLasso step cost sameReading samePair isZero start candidates) :=
  let result := fun xs => LassoScanResult step cost sameReading samePair start xs
    (findNonzeroArchiveLasso step cost sameReading samePair isZero start xs)
  List.rec (motive := result) (fun _ value _ no _ => False.elim (absentArrival value no))
    (fun head tail ih =>
      let later := findNonzeroArchiveLasso step cost sameReading samePair isZero start tail
      let candidate := archiveLassoDiscrepancy step cost sameReading samePair start head.fst head.snd
      let claim := LassoScanResult step cost sameReading samePair start (List.cons head tail)
      let check gap := Bool.rec (motive := fun _ => Option (PProd (ArchiveLasso A R) Int))
        (.some ⟨head, gap⟩) later (isZero gap)
      Option.casesOn (motive := fun eval => Eq candidate eval → claim
        (Option.casesOn (motive := fun _ => Option (PProd (ArchiveLasso A R) Int)) eval later check)) candidate
        (fun no => preserveScanResult step cost sameReading samePair start head tail _
          (fun gap hit => False.elim (absentArrival gap (no.symm.trans hit))) ih)
        (fun gap occurred => Bool.rec (motive := fun bit => Eq (isZero gap) bit → claim
          (Bool.rec (motive := fun _ => Option (PProd (ArchiveLasso A R) Int)) (.some ⟨head, gap⟩) later bit))
          (fun nonzero => And.intro (Exists.intro Nat.zero rfl) (And.intro occurred (fun zero =>
            Eq.subst (motive := Bool.rec (motive := fun _ => Prop) True False)
              (nonzero.symm.trans ((zeroSound gap).mpr zero)) True.intro)))
          (fun zero => preserveScanResult step cost sameReading samePair start head tail _
            (fun _ hit => (congrArg (fun (o : Option Int) => o.getD gap) (hit.symm.trans occurred)).trans
              ((zeroSound gap).mp zero)) ih) (isZero gap) rfl)
        rfl) candidates

/-- Exhausting the candidate list certifies zero weight on every successful
    lasso replay at an index of that list. -/
theorem findNonzeroArchiveLasso_none (samePair : PProd S S → PProd S S → Bool)
    (isZero : Int → Bool) (zeroSound : ∀ gap, Iff (Eq (isZero gap) Bool.true) (Eq gap Int.zero))
    (start : PProd S S) (candidates : List (ArchiveLasso A R))
    (none : Eq (findNonzeroArchiveLasso step cost sameReading samePair isZero start candidates) .none)
    (i : Nat) (candidate : ArchiveLasso A R) (gap : Int) (inList : Eq (archiveStartAt candidates i) (.some candidate))
    (ok : Eq (archiveLassoDiscrepancy step cost sameReading samePair start candidate.fst candidate.snd) (.some gap)) :
    Eq gap Int.zero :=
  (Eq.subst (motive := LassoScanResult step cost sameReading samePair start candidates) none
    (findNonzeroArchiveLasso_spec step cost sameReading samePair isZero zeroSound start candidates)) i candidate gap inList ok

/-- A reported lasso comes from the supplied list and replays to its
    reported nonzero weight. -/
theorem findNonzeroArchiveLasso_some (samePair : PProd S S → PProd S S → Bool)
    (isZero : Int → Bool) (zeroSound : ∀ gap, Iff (Eq (isZero gap) Bool.true) (Eq gap Int.zero))
    (start : PProd S S) (candidates : List (ArchiveLasso A R)) (candidate : ArchiveLasso A R) (gap : Int)
    (found : Eq (findNonzeroArchiveLasso step cost sameReading samePair isZero start candidates) (.some ⟨candidate, gap⟩)) :
    And (Exists (fun i => Eq (archiveStartAt candidates i) (.some candidate)))
      (And (Eq (archiveLassoDiscrepancy step cost sameReading samePair start candidate.fst candidate.snd) (.some gap))
        (Not (Eq gap Int.zero))) :=
  Eq.subst (motive := LassoScanResult step cost sameReading samePair start candidates) found
    (findNonzeroArchiveLasso_spec step cost sameReading samePair isZero zeroSound start candidates)


theorem findNonzeroArchiveLasso_none_iff_bounded_returns
    (correct : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (samePair : PProd S S → PProd S S → Bool)
    (pairSound : ∀ p q, Iff (Eq (samePair p q) Bool.true) (Eq p q))
    (isZero : Int → Bool) (zeroSound : ∀ gap, Iff (Eq (isZero gap) Bool.true) (Eq gap Int.zero))
    (start : PProd S S) (budget : Nat) (candidates : List (ArchiveLasso A R))
    (complete : ∀ (lasso : ArchiveLasso A R) atPair offset weight,
      archiveWeightedWalk step cost lasso.fst start atPair offset →
      archiveWeightedWalk step cost lasso.snd atPair atPair weight →
      Nat.le (lasso.fst.length.add lasso.snd.length) budget →
      Exists (fun i => Eq (archiveStartAt candidates i) (.some lasso)))
    (within : ∀ i (lasso : ArchiveLasso A R), Eq (archiveStartAt candidates i) (.some lasso) →
      Nat.le (lasso.fst.length.add lasso.snd.length) budget) :
    Iff (Eq (findNonzeroArchiveLasso step cost sameReading samePair isZero start candidates) .none)
      (∀ initial segment atPair offset weight,
        archiveWeightedWalk step cost initial start atPair offset →
        archiveWeightedWalk step cost segment atPair atPair weight →
        Nat.le (initial.length.add segment.length) budget → Eq weight Int.zero) :=
  Iff.intro
    (fun none initial segment atPair offset weight reaches closes small =>
      let candidate : ArchiveLasso A R := ⟨initial, segment⟩
      let replay := (archiveLassoDiscrepancy_correct_iff step cost sameReading correct samePair pairSound
        start initial segment weight).mpr (Exists.intro atPair (Exists.intro offset (And.intro reaches closes)))
      (complete candidate atPair offset weight reaches closes small).elim fun i listed =>
        findNonzeroArchiveLasso_none step cost sameReading samePair isZero zeroSound
          start candidates none i candidate weight listed replay)
    (fun zero =>
      let scan := findNonzeroArchiveLasso step cost sameReading samePair isZero start candidates
      Option.casesOn (motive := fun result => Eq scan result → Eq result .none) scan
        (fun _ => rfl)
        (fun found hit =>
          let evidence := findNonzeroArchiveLasso_some step cost sameReading samePair isZero zeroSound
            start candidates found.fst found.snd hit
          evidence.left.elim fun i listed =>
            let real := (archiveLassoDiscrepancy_correct_iff step cost sameReading correct samePair pairSound
              start found.fst.fst found.fst.snd found.snd).mp evidence.right.left
            real.elim fun atPair rest => rest.elim fun offset replay =>
            False.elim (evidence.right.right (zero found.fst.fst found.fst.snd atPair offset found.snd
              replay.left replay.right (within i found.fst listed)))) rfl)


/-- A reported lasso rules out every uniform bound on the signed costs of
    the two starting-state replays. -/
theorem findNonzeroArchiveLasso_refutes_uniform_gap
    (correct : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (samePair : PProd S S → PProd S S → Bool)
    (pairSound : ∀ p q, Iff (Eq (samePair p q) Bool.true) (Eq p q))
    (isZero : Int → Bool) (zeroSound : ∀ gap, Iff (Eq (isZero gap) Bool.true) (Eq gap Int.zero))
    (start : PProd S S) (candidates : List (ArchiveLasso A R)) (candidate : ArchiveLasso A R) (gap : Int)
    (found : Eq (findNonzeroArchiveLasso step cost sameReading samePair isZero start candidates) (.some ⟨candidate, gap⟩)) :
    ∀ limit : Int, Not (∀ record left right,
      Eq (replayArchiveClock step cost sameReading record start.fst) (.some left) →
      Eq (replayArchiveClock step cost sameReading record start.snd) (.some right) →
      And ((left.sub right).le limit) ((right.sub left).le limit)) :=
  let report := findNonzeroArchiveLasso_some step cost sameReading samePair isZero zeroSound
    start candidates candidate gap found
  let lasso := (archiveLassoDiscrepancy_correct_iff step cost sameReading correct samePair pairSound
    start candidate.fst candidate.snd gap).mp report.right.left
  fun limit bounds => lasso.elim fun _ rest => rest.elim fun _ replay =>
    report.right.right (bounded_replays_force_closed_archive_zero step cost sameReading correct
      replay.left replay.right limit bounds)

/-- A complete list of short candidate returns and the short replay gaps
    together certify a bound for all replays from the given pair of starts. -/
theorem archiveLassoScan_and_short_bounds_correct
    (correct : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (samePair : PProd S S → PProd S S → Bool)
    (pairSound : ∀ p q, Iff (Eq (samePair p q) Bool.true) (Eq p q))
    (isZero : Int → Bool) (zeroSound : ∀ gap, Iff (Eq (isZero gap) Bool.true) (Eq gap Int.zero))
    (start : PProd S S) (states : List S) (compare : ∀ x y : S, Or (Eq x y) (Not (Eq x y)))
    (listsStates : ∀ x, Exists (fun j => Eq (archiveStartAt states j) (.some x)))
    (candidates : List (ArchiveLasso A R)) (limit : Int) :
    let budget := states.length.mul states.length.pred
    let within (record : List (PProd A R)) := ∀ left right,
      Eq (replayArchiveClock step cost sameReading record start.fst) (.some left) →
      Eq (replayArchiveClock step cost sameReading record start.snd) (.some right) →
      And ((left.sub right).le limit) ((right.sub left).le limit)
    (∀ (lasso : ArchiveLasso A R) atPair offset weight,
      archiveWeightedWalk step cost lasso.fst start atPair offset →
      archiveWeightedWalk step cost lasso.snd atPair atPair weight →
      Nat.le (lasso.fst.length.add lasso.snd.length) budget →
      Exists (fun i => Eq (archiveStartAt candidates i) (.some lasso))) →
    (∀ i (lasso : ArchiveLasso A R), Eq (archiveStartAt candidates i) (.some lasso) →
      Nat.le (lasso.fst.length.add lasso.snd.length) budget) →
    Iff (∀ record, within record)
      (And (Eq (findNonzeroArchiveLasso step cost sameReading samePair isZero start candidates) .none)
        (∀ record, Nat.le (List.length record) budget → within record)) :=
  fun complete listed =>
    let loopCheck := findNonzeroArchiveLasso_none_iff_bounded_returns step cost sameReading correct
      samePair pairSound isZero zeroSound start (states.length.mul states.length.pred) candidates complete listed
    let finite := archive_replay_gap_bound_iff_bounded_lassos step cost sameReading correct start limit
      compare states listsStates
    Iff.trans finite (Iff.intro
      (fun verified => And.intro
        (loopCheck.mpr (fun _ _ _ _ _ reaches closes short => verified.left reaches closes short)) verified.right)
      (fun verified => And.intro
        (fun reaches closes short => loopCheck.mp verified.left _ _ _ _ _ reaches closes short) verified.right))

end Omega.Computability
