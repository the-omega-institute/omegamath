/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchiveClockLasso
import all OmegaMath.Computability.ArchiveClockLasso
import all OmegaMath.Computability.ArchiveClockLassoEnumeration
import all OmegaMath.Computability.ArchiveClockFiniteWalk

import all OmegaMath.Computability.ArchiveClockApproximation

/-! Omega original.

Exact signed extrema and reachable closed returns for finite archive clocks.
-/

public section

namespace Omega.Computability
open Omega

universe u v w
variable {S : Type u} {A : Type v} {R : Type w}
variable (step : S → A → Option (PProd S R)) (cost : S → A → Int)
variable (sameReading : R → R → Bool)

abbrev WeightedRowEntry (S : Type u) := PProd (PProd S S) Int

private noncomputable def readingEdge (entry : WeightedRowEntry S) (readingMatches : Bool) :
    Option (WeightedRowEntry S) :=
  Bool.rec (motive := fun _ => Option (WeightedRowEntry S)) .none (.some entry) readingMatches

noncomputable def archiveSynchronizedEdge (origin : PProd S S) (action : A) :
    Option (WeightedRowEntry S) :=
  onArrival (step origin.fst action) (fun left => onArrival (step origin.snd action) (fun right =>
    readingEdge ⟨⟨left.fst, right.fst⟩, (cost origin.fst action).sub (cost origin.snd action)⟩
      (sameReading left.snd right.snd)))

private theorem readingEdge_iff (observed expected : R) (entry target : WeightedRowEntry S)
    (reflects : ∀ a b, Iff (Eq (sameReading a b) Bool.true) (Eq a b)) :
    Iff (Eq (readingEdge entry (sameReading observed expected)) (.some target))
      (And (Eq observed expected) (Eq entry target)) :=
  Bool.rec (motive := fun b => Eq (sameReading observed expected) b →
      Iff (Eq (readingEdge entry b) (.some target)) (And (Eq observed expected) (Eq entry target)))
    (fun mismatch => Iff.intro (fun impossible => False.elim (absentArrival target impossible))
      (fun equal => False.elim (Eq.subst (motive := Bool.rec (motive := fun _ => Prop) True False)
        (mismatch.symm.trans ((reflects observed expected).mpr equal.left)) True.intro)))
    (fun matched => Iff.intro
      (fun found => And.intro ((reflects observed expected).mp matched)
        (congrArg (fun (o : Option (WeightedRowEntry S)) => o.getD target) found))
      (fun evidence => congrArg Option.some evidence.right))
    (sameReading observed expected) rfl

theorem archiveSynchronizedEdge_correct_iff
    (reflects : ∀ a b, Iff (Eq (sameReading a b) Bool.true) (Eq a b))
    (origin target : PProd S S) (action : A) (weight : Int) :
    Iff (Eq (archiveSynchronizedEdge step cost sameReading origin action) (.some ⟨target, weight⟩))
      (Exists (fun reading => And (Eq (step origin.fst action) (.some ⟨target.fst, reading⟩))
        (And (Eq (step origin.snd action) (.some ⟨target.snd, reading⟩))
          (Eq ((cost origin.fst action).sub (cost origin.snd action)) weight)))) :=
  let edge := PProd.mk target weight
  let leftRun := step origin.fst action
  let rightRun := step origin.snd action
  let charge := (cost origin.fst action).sub (cost origin.snd action)
  let combine (l r : PProd S R) := readingEdge ⟨⟨l.fst, r.fst⟩, charge⟩ (sameReading l.snd r.snd)
  let law := onArrival_iff leftRun (fun l => onArrival rightRun (combine l)) edge
  Iff.intro
    (fun emitted => (law.mp emitted).elim fun l left =>
      ((onArrival_iff rightRun (combine l) edge).mp left.right).elim fun r right =>
      let correct := (readingEdge_iff sameReading l.snd r.snd _ edge reflects).mp right.right
      let state := congrArg PProd.fst correct.right
      let viaLeft := Eq.map₂ PProd.mk (congrArg PProd.fst state) (Eq.refl l.snd)
      let viaRight := Eq.map₂ PProd.mk (congrArg PProd.snd state) correct.left.symm
      Exists.intro l.snd (And.intro (left.left.trans (congrArg Option.some viaLeft))
        (And.intro (right.left.trans (congrArg Option.some viaRight)) (congrArg PProd.snd correct.right))))
    (fun certified => certified.elim fun reading evidence =>
      let l := PProd.mk target.fst reading
      let r := PProd.mk target.snd reading
      let checked := (readingEdge_iff sameReading reading reading _ edge reflects).mpr
        (And.intro rfl (congrArg (fun d : Int => PProd.mk target d) evidence.right.right))
      law.mpr (Exists.intro l (And.intro evidence.left ((onArrival_iff rightRun (combine l) edge).mpr
        (Exists.intro r (And.intro evidence.right.left checked))))))

/-- The outgoing weighted row tries the supplied actions once at an ordered pair. -/
noncomputable def archiveSynchronizedRow (actions : List A) (origin : PProd S S) : List (WeightedRowEntry S) :=
  List.rec .nil (fun action _ tail => Option.casesOn (motive := fun _ => List (WeightedRowEntry S))
    (archiveSynchronizedEdge step cost sameReading origin action) tail (fun next => .cons next tail)) actions


private theorem synchronized_row_indexed_iff (actions : List A) (origin : PProd S S)
    (entry : WeightedRowEntry S) :
    Iff (Listed entry (archiveSynchronizedRow step cost sameReading actions origin))
      (Exists (fun action => And (Listed action actions)
        (Eq (archiveSynchronizedEdge step cost sameReading origin action) (.some entry)))) :=
  let row := fun actions => archiveSynchronizedRow step cost sameReading actions origin
  let atAction : A → Prop := fun a => Eq (archiveSynchronizedEdge step cost sameReading origin a) (.some entry)
  let seen (actions : List A) := Exists (fun a => And (Listed a actions) (atAction a))
  List.rec (motive := fun actions => Iff (Listed entry (row actions)) (seen actions))
    (Iff.intro False.elim (fun existsAction => existsAction.elim fun _ hit => hit.left))
    (fun a rest ih =>
      let edge := archiveSynchronizedEdge step cost sameReading origin a
      Option.casesOn (motive := fun result => Eq edge result →
          Iff (Listed entry (Option.casesOn (motive := fun _ => List (WeightedRowEntry S)) result (row rest)
              (fun next => List.cons next (row rest)))) (seen (List.cons a rest))) edge
        (fun empty => Iff.intro
          (fun h => (ih.mp h).elim fun j sought => Exists.intro j (And.intro (Or.inr sought.left) sought.right))
          (fun found => found.elim fun j indexed => indexed.left.elim
            (fun first => False.elim (absentArrival entry (empty.symm.trans (Eq.subst (motive := atAction) first indexed.right))))
            (fun later => ih.mpr (Exists.intro j (And.intro later indexed.right)))))
        (fun _edgeInfo emitted => Iff.intro
          (fun hit => hit.elim
            (fun first => Exists.intro a (And.intro (Or.inl rfl) (emitted.trans (congrArg Option.some first.symm))))
            (fun later => (ih.mp later).elim fun j found => Exists.intro j (And.intro (Or.inr found.left) found.right)))
          (fun found => found.elim fun j indexed => indexed.left.elim
            (fun first =>
              let selected := Eq.subst (motive := atAction) first indexed.right
              Or.inl (congrArg (fun (o : Option (WeightedRowEntry S)) => o.getD entry) (selected.symm.trans emitted)))
            (fun later => Or.inr (ih.mpr (Exists.intro j (And.intro later indexed.right)))))) rfl) actions

/-- The generated edge list covers exactly the realizable singleton archive
    transitions among the listed actions. -/
theorem archiveSynchronizedRow_correct_iff
    (reflects : ∀ a b, Iff (Eq (sameReading a b) Bool.true) (Eq a b))
    (actions : List A) (origin target : PProd S S) (weight : Int) :
    Iff (Exists (fun i => Eq (archiveStartAt (archiveSynchronizedRow step cost sameReading actions origin) i)
      (.some ⟨target, weight⟩)))
      (Exists (fun action => And (Exists (fun i => Eq (archiveStartAt actions i) (.some action)))
        (Exists (fun reading => archiveWeightedWalk step cost (.cons ⟨action, reading⟩ .nil) origin target weight)))) :=
  let inRow := listed_iff_index (PProd.mk target weight) (archiveSynchronizedRow step cost sameReading actions origin)
  let law := synchronized_row_indexed_iff step cost sameReading actions origin (PProd.mk target weight)
  let fact := fun a => archiveSynchronizedEdge_correct_iff step cost sameReading reflects origin target a weight
  Iff.intro
    (fun rowItem => (law.mp (inRow.mpr rowItem)).elim fun action valid =>
      (fact action).mp valid.right |>.elim fun reading replay =>
      let l := cost origin.fst action
      let r := cost origin.snd action
      let first := archiveEnds_single step cost origin.fst target.fst action reading replay.left
      let last := archiveEnds_single step cost origin.snd target.snd action reading replay.right.left
      let source := (listed_iff_index action actions).mp valid.left
      Exists.intro action (And.intro source (Exists.intro reading
        (Exists.intro l (Exists.intro r (And.intro first (And.intro last replay.right.right)))))))
    (fun witness => witness.elim fun action seen => seen.right.elim fun reading movie =>
      movie.elim fun left rest => rest.elim fun right realizations =>
      let l := singleton_replay step cost ⟨action, reading⟩ origin.fst target.fst left realizations.left
      let r := singleton_replay step cost ⟨action, reading⟩ origin.snd target.snd right realizations.right.left
      let charge := (Eq.map₂ Int.sub l.right r.right).symm.trans realizations.right.right
      let emitted := (fact action).mpr (Exists.intro reading (And.intro l.left (And.intro r.left charge)))
      inRow.mp (law.mpr (Exists.intro action (And.intro ((listed_iff_index action actions).mpr seen.left) emitted))))

end Omega.Computability
namespace Omega.Computability.ArchiveTables
open Omega

abbrev Bounds := PProd Int Int
def Tight (P : Int → Prop) (b : Bounds) :=
  And (P b.fst) (And (P b.snd) (∀ z, P z → And (b.fst.le z) (z.le b.snd)))
def Shift (w : Int) (P : Int → Prop) (z : Int) :=
  Exists (fun d => And (P d) (Eq (w.add d) z))
noncomputable def move (w : Int) (b : Bounds) : Bounds := ⟨w.add b.fst, w.add b.snd⟩
noncomputable def merge (a b : Bounds) : Bounds :=
  ⟨(addCostBounds a.fst b).fst, (addCostBounds a.snd b).snd⟩

theorem shiftTight {P b} (w : Int) (h : Tight P b) : Tight (Shift w P) (move w b) :=
  And.intro (Exists.intro _ (And.intro h.left rfl)) (And.intro
    (Exists.intro _ (And.intro h.right.left rfl)) (fun _ hz => hz.elim fun d hd =>
      Eq.subst (motive := fun z => And ((w.add b.fst).le z) (z.le (w.add b.snd))) hd.right
        (And.intro (Int.add_le_add_left (h.right.right d hd.left).left w)
          (Int.add_le_add_left (h.right.right d hd.left).right w))))

theorem mergeTight {P Q a b} (p : Tight P a) (q : Tight Q b) :
    Tight (fun z => Or (P z) (Q z)) (merge a b) :=
  let lo := addCostLower a.fst b
  let hi := addCostUpper a.snd b
  And.intro (lo.right.right.elim (fun h => Or.inl (Eq.subst (motive := P) h.symm p.left))
      (fun h => Or.inr (Eq.subst (motive := Q) h.symm q.left)))
    (And.intro (hi.right.right.elim
      (fun h => Or.inl (Eq.subst (motive := P) h.symm p.right.left))
      (fun h => Or.inr (Eq.subst (motive := Q) h.symm q.right.left)))
      (fun z hz => hz.elim
        (fun h => And.intro (Int.le_trans lo.left (p.right.right z h).left)
          (Int.le_trans (p.right.right z h).right hi.left))
        (fun h => And.intro (Int.le_trans lo.right.left (q.right.right z h).left)
          (Int.le_trans (q.right.right z h).right hi.right.left))))

universe u
variable {V : Type u}
noncomputable def row {T : Type} (stop : T) (join : T → T → T) (shift : Int → T → T)
    (prev : V → T) (es : List (PProd V Int)) : T :=
  List.rec stop (fun e _ rest => join (shift e.snd (prev e.fst)) rest) es
variable (edges : V → List (PProd V Int))
noncomputable def paths {T : Type} (stop : T) (join : T → T → T) (shift : Int → T → T)
    (k : Nat) : V → T :=
  Nat.rec (fun _ => stop) (fun _ prev v => row stop join shift prev (edges v)) k

def union (P Q : Int → Prop) (z : Int) := Or (P z) (Q z)
noncomputable abbrev gaps := paths edges (Eq Int.zero) union Shift
noncomputable abbrev bounds := paths edges ⟨Int.zero, Int.zero⟩ merge move

theorem tableTight (k : Nat) (v : V) : Tight (gaps edges k v) (bounds edges k v) :=
  let stop : Tight (Eq Int.zero) ⟨Int.zero, Int.zero⟩ :=
    And.intro rfl (And.intro rfl (fun _ h => And.intro (Int.le_of_eq h) (Int.le_of_eq h.symm)))
  Nat.rec (motive := fun n => ∀ x, Tight (gaps edges n x) (bounds edges n x))
    (fun _ => stop) (fun n ih x => List.rec (motive := fun es => Tight
      (row (Eq Int.zero) union Shift (gaps edges n) es)
      (row ⟨Int.zero, Int.zero⟩ merge move (bounds edges n) es))
      stop (fun e _ rest => mergeTight (shiftTight e.snd (ih e.fst)) rest) (edges x)) k v

noncomputable abbrev update (f : V → Bounds) := row ⟨Int.zero, Int.zero⟩ merge move f

end Omega.Computability.ArchiveTables

namespace Omega.Computability.ArchiveTables
open Omega
universe u v w
variable {V : Type u}

private theorem row_gap_iff (prev : V → Int → Prop) (es : List (PProd V Int)) (z : Int) :
    Iff (row (Eq Int.zero) union Shift prev es z)
      (Or (Eq Int.zero z) (Exists (fun (edge : PProd V Int) => And (Listed edge es) (Shift edge.snd (prev edge.fst) z)))) :=
  let goal xs := Or (Eq Int.zero z)
    (Exists (fun (edge : PProd V Int) => And (Listed edge xs) (Shift edge.snd (prev edge.fst) z)))
  List.rec (motive := fun xs => Iff (row (Eq Int.zero) union Shift prev xs z) (goal xs))
    (Iff.intro Or.inl (fun result => result.elim (fun zero => zero)
      (fun hit => hit.elim fun _ impossible => False.elim impossible.left)))
    (fun edge tail ih => Iff.intro
      (fun either => either.elim
        (fun first => Or.inr (Exists.intro (p := fun e : PProd V Int => And (Listed e (.cons edge tail)) (Shift e.snd (prev e.fst) z)) edge (And.intro (Or.inl rfl) first)))
        (fun later => (ih.mp later).elim Or.inl (fun hit => hit.elim fun next info =>
          Or.inr (Exists.intro next (And.intro (Or.inr info.left) info.right)))))
      (fun either => either.elim (fun zero => Or.inr (ih.mpr (Or.inl zero)))
        (fun hit => hit.elim fun next info => info.left.elim
          (fun same => Or.inl (Eq.subst (motive := fun x : PProd V Int => Shift x.snd (prev x.fst) z) same info.right))
          (fun later => Or.inr (ih.mpr (Or.inr (Exists.intro next (And.intro later info.right)))))))) es

variable {A : Type v} {R : Type w}
variable (step : V → A → Option (PProd V R)) (cost : V → A → Int)
variable (sameReading : R → R → Bool) (actions : List A)

@[expose] public def ShortGap (k : Nat) (origin : PProd V V) (gap : Int) : Prop :=
  Exists (fun record : List (PProd A R) => Exists (fun finish =>
    And (Nat.le record.length k) (archiveWeightedWalk step cost record origin finish gap)))

theorem archive_table_gap_iff
    (reflected : ∀ a b, Iff (Eq (sameReading a b) Bool.true) (Eq a b))
    (complete : ∀ a, Exists (fun i => Eq (archiveStartAt actions i) (.some a)))
    (k : Nat) (origin : PProd V V) (gap : Int) :
    Iff (gaps (archiveSynchronizedRow step cost sameReading actions) k origin gap)
      (ShortGap step cost k origin gap) :=
  let edges := archiveSynchronizedRow step cost sameReading actions
  let goal n := ∀ start weight, Iff (gaps edges n start weight) (ShortGap step cost n start weight)
  let empty (n : Nat) (start : PProd V V) (weight : Int) (zero : Eq Int.zero weight) :
      ShortGap step cost n start weight :=
    Exists.intro .nil (Exists.intro start (And.intro (Nat.zero_le n)
      (Eq.subst (motive := archiveWeightedWalk step cost .nil start start) zero
        (empty_weighted step cost start))))
  Nat.rec (motive := goal)
    (fun start weight => Iff.intro (empty Nat.zero start weight)
      (fun witness => witness.elim fun record h => h.elim fun finish walk =>
        List.casesOn (motive := fun xs => And (Nat.le xs.length Nat.zero)
            (archiveWeightedWalk step cost xs start finish weight) → Eq Int.zero weight) record
          (fun evidence => (empty_endpoints step cost evidence.right).right.symm)
          (fun _entry rest evidence => False.elim (Nat.not_succ_le_zero rest.length evidence.left)) walk))
    (fun n ih start weight =>
      let split := row_gap_iff (gaps edges n) (edges start) weight
      let rowLaw := fun next charge => archiveSynchronizedRow_correct_iff step cost sameReading
        reflected actions start next charge
      Iff.intro
        (fun computed => (split.mp computed).elim (empty n.succ start weight)
          (fun hit => hit.elim fun edge h =>
            have fromRow := (listed_iff_index edge (edges start)).mp h.left
            ((rowLaw edge.fst edge.snd).mp fromRow).elim fun action first =>
              first.right.elim fun reading legal => h.right.elim fun tailWeight shifted =>
                ((ih edge.fst tailWeight).mp shifted.left).elim fun tail rest =>
                  rest.elim fun finish evidence =>
                    let walk := append_weighted_archive_walk step cost legal evidence.right
                    Exists.intro (.cons ⟨action, reading⟩ tail) (Exists.intro finish
                      (And.intro (Nat.succ_le_succ evidence.left)
                        (Eq.subst (motive := archiveWeightedWalk step cost (.cons ⟨action, reading⟩ tail)
                          start finish) shifted.right walk)))))
        (fun witness => witness.elim fun record h => h.elim fun finish walk =>
          List.casesOn (motive := fun xs => And (Nat.le xs.length n.succ)
              (archiveWeightedWalk step cost xs start finish weight) → gaps edges n.succ start weight) record
            (fun evidence => split.mpr (Or.inl (empty_endpoints step cost evidence.right).right.symm))
            (fun entry tail evidence =>
              (split_weighted_archive_walk step cost (front := .cons entry .nil) (back := tail)
                  evidence.right).elim fun next first =>
                first.elim fun charge rest => rest.elim fun subtotal parts =>
                  let found := (rowLaw next charge).mpr
                    (Exists.intro entry.fst (And.intro (complete entry.fst)
                      (Exists.intro entry.snd parts.left)))
                  let membership := (listed_iff_index (PProd.mk next charge) (edges start)).mpr found
                  let within : ShortGap step cost n next subtotal := Exists.intro tail (Exists.intro finish
                    (And.intro (Nat.le_of_succ_le_succ evidence.left) parts.right.left))
                  split.mpr (Or.inr (Exists.intro (PProd.mk next charge) (And.intro membership
                    (Exists.intro subtotal (And.intro ((ih next subtotal).mpr within) parts.right.right.symm)))))) walk)) k origin gap

end Omega.Computability.ArchiveTables

namespace Omega.Computability.ArchiveTables
open Omega
universe u v w
variable {V : Type u} {A : Type v} {R : Type w}
variable (step : V → A → Option (PProd V R)) (cost : V → A → Int)
variable (sameReading : R → R → Bool) (actions : List A)
variable (reflected : ∀ a b, Iff (Eq (sameReading a b) Bool.true) (Eq a b))
variable (complete : ∀ a, Exists (fun i => Eq (archiveStartAt actions i) (.some a)))

include reflected complete in
/-- Both endpoints are achieved by actual short replays and enclose every short gap. -/
theorem archive_table_tight (k : Nat) (origin : PProd V V) :
    Tight (ShortGap step cost k origin) (bounds (archiveSynchronizedRow step cost sameReading actions) k origin) :=
  let edges := archiveSynchronizedRow step cost sameReading actions
  let law := archive_table_gap_iff step cost sameReading actions reflected complete k origin
  let report := tableTight edges k origin
  And.intro ((law _).mp report.left) (And.intro ((law _).mp report.right.left)
    (fun weight witness => report.right.right weight ((law weight).mpr witness)))

private theorem tight_bounds_unique {P : Int → Prop} {a b : Bounds}
    (h : Tight P a) (j : Tight P b) : Eq a b :=
  Eq.map₂ PProd.mk
    (Int.le_antisymm (h.right.right b.fst j.left).left (j.right.right a.fst h.left).left)
    (Int.le_antisymm (j.right.right a.snd h.right.left).right (h.right.right b.snd j.right.left).right)

end Omega.Computability.ArchiveTables

namespace Omega.Computability.ArchiveTables
open Omega
universe u v w
variable {V : Type u}

private theorem stableAfterWithin (edges : V → List (PProd V Int)) (within : V → Prop)
    (next : ∀ start (edge : PProd V Int), within start → Listed edge (edges start) → within edge.fst)
    (k : Nat) (fixed : ∀ p, within p → Eq (bounds edges k.succ p) (bounds edges k p))
    (t : Nat) (p : V) (here : within p) : Eq (bounds edges (k.add t) p) (bounds edges k p) :=
  have congrRow (f g : V → Bounds) (h : ∀ x, within x → Eq (f x) (g x)) (es : List (PProd V Int)) :
      (∀ e, Listed e es → within e.fst) → Eq (update f es) (update g es) :=
    List.rec (motive := fun xs => (∀ (e : PProd V Int), Listed e xs → within e.fst) →
      Eq (update f xs) (update g xs)) (fun _ => rfl)
      (fun e _ ih covers => Eq.map₂ merge
        (congrArg (move e.snd) (h e.fst (covers e (Or.inl rfl))))
        (ih (fun later listed => covers later (Or.inr listed)))) es
  Nat.rec (motive := fun n => ∀ x, within x → Eq (bounds edges (k.add n) x) (bounds edges k x))
    (fun x _ => congrArg (fun j => bounds edges j x) (Nat.add_zero k))
    (fun n ih x hx => (congrArg (fun j => bounds edges j x) (Nat.add_succ k n)).trans
      ((congrRow (bounds edges (k.add n)) (bounds edges k) ih (edges x)
        (fun e occurs => next x e hx occurs)).trans (fixed x hx))) t p here

private theorem negation_reverses_le {a b : Int} (h : a.le b) : b.neg.le a.neg :=
  let total := a.neg.add b.neg
  have lo : Eq (a.add total) b.neg :=
    (Int.add_assoc a a.neg b.neg).symm.trans
      ((congrArg (fun x : Int => x.add b.neg) (Int.sub_self a)).trans (Int.zero_add b.neg))
  have hi : Eq (b.add total) a.neg :=
    (congrArg b.add (Int.add_comm a.neg b.neg)).trans
      ((Int.add_assoc b b.neg a.neg).symm.trans
        ((congrArg (fun x : Int => x.add a.neg) (Int.sub_self b)).trans (Int.zero_add a.neg)))
  Eq.subst (motive := fun x : Int => b.neg.le x) hi
    (Eq.subst (motive := fun x : Int => x.le (b.add total)) lo (Int.add_le_add_right h total))

variable {A : Type v} {R : Type w}
variable (step : V → A → Option (PProd V R)) (cost : V → A → Int)
variable (sameReading : R → R → Bool) (actions : List A)
variable (reflected : ∀ a b, Iff (Eq (sameReading a b) Bool.true) (Eq a b))
variable (complete : ∀ a, Exists (fun i => Eq (archiveStartAt actions i) (.some a)))

/-- The terminal pair of some legal common archive from the original pair. -/
@[expose] public def ArchiveReaches (root target : PProd V V) : Prop :=
  Exists (fun record : List (PProd A R) => Exists (fun gap : Int =>
    archiveWeightedWalk step cost record root target gap))

private theorem archiveReaches_follow {p q r : PProd V V} (front : ArchiveReaches step cost p q)
    {record gap} (back : archiveWeightedWalk step cost record q r gap) : ArchiveReaches step cost p r :=
  front.elim fun before total => total.elim fun offset visited =>
    Exists.intro (before.append record) (Exists.intro (offset.add gap)
      (append_weighted_archive_walk step cost visited back))

include reflected in
private theorem archive_rows_stay_reachable (root : PProd V V) (p : PProd V V)
    (e : WeightedRowEntry V) (here : ArchiveReaches step cost root p)
    (occurs : Listed e (archiveSynchronizedRow step cost sameReading actions p)) :
    ArchiveReaches step cost root e.fst :=
  let found := (listed_iff_index e (archiveSynchronizedRow step cost sameReading actions p)).mp occurs
  ((archiveSynchronizedRow_correct_iff step cost sameReading reflected actions p e.fst e.snd).mp found).elim
    fun _ witness => witness.right.elim fun _ record => archiveReaches_follow step cost here record

include reflected complete in
private theorem archive_reachable_fixed_bounds (root : PProd V V) (k : Nat)
    (fixed : ∀ p, ArchiveReaches step cost root p →
      Eq (bounds (archiveSynchronizedRow step cost sameReading actions) k.succ p)
        (bounds (archiveSynchronizedRow step cost sameReading actions) k p))
    {record finish gap} (walk : archiveWeightedWalk step cost record root finish gap) :
    let interval := bounds (archiveSynchronizedRow step cost sameReading actions) k root
    And (interval.fst.le gap) (gap.le interval.snd) :=
  let edges := archiveSynchronizedRow step cost sameReading actions
  let budget := k.add record.length
  let report := archive_table_tight step cost sameReading actions reflected complete budget root
  have witness : ShortGap step cost budget root gap :=
    Exists.intro record (Exists.intro finish (And.intro (Nat.le_add_left record.length k) walk))
  have here : ArchiveReaches step cost root root :=
    Exists.intro .nil (Exists.intro Int.zero (empty_weighted step cost root))
  Eq.subst (motive := fun interval : Bounds => And (interval.fst.le gap) (gap.le interval.snd))
    (stableAfterWithin edges (ArchiveReaches step cost root)
      (archive_rows_stay_reachable step cost sameReading actions reflected root) k fixed record.length root here)
    (report.right.right gap witness)

include reflected complete in
/-- For one original pair, compare consecutive layers only on reachable pairs.
    This detects every reachable nonzero return, even if the full graph also
    contains nonzero returns outside that reachable set. -/
theorem archive_table_stable_iff_reachable_closed_zero (root : PProd V V)
    (compare : ∀ x y : V, Or (Eq x y) (Not (Eq x y))) (states : List V)
    (listsStates : ∀ x, Exists (fun i => Eq (archiveStartAt states i) (.some x))) :
    let edges := archiveSynchronizedRow step cost sameReading actions
    let k := states.length.mul states.length.pred
    Iff (∀ p, ArchiveReaches step cost root p → Eq (bounds edges k.succ p) (bounds edges k p))
      (∀ p, ArchiveReaches step cost root p → ∀ segment gap,
        archiveWeightedWalk step cost segment p p gap → Eq gap Int.zero) :=
  let edges := archiveSynchronizedRow step cost sameReading actions
  let k := states.length.mul states.length.pred
  let report := archive_table_tight step cost sameReading actions reflected complete
  Iff.intro
    (fun fixed _p reached _segment _gap closed => reached.elim fun _initial had => had.elim fun _offset reaches =>
      let interval := bounds edges k root
      let merged := addCostUpper interval.fst.neg (PProd.mk interval.snd interval.snd)
      bounded_replays_force_closed_archive_zero step cost sameReading reflected reaches closed _
        (fun record l r hl hr =>
          (matching_replays_form_weighted_walk step cost sameReading reflected record root.fst root.snd l r hl hr).elim
            fun finish path =>
              have fit := archive_reachable_fixed_bounds step cost sameReading actions reflected complete root k fixed
                (record := record) (finish := finish) (gap := l.sub r) path
              And.intro (Int.le_trans fit.right merged.right.left)
                (Eq.subst (motive := fun x : Int => x.le (addCostBounds interval.fst.neg ⟨interval.snd, interval.snd⟩).snd)
                  (Int.neg_sub l r) (Int.le_trans (negation_reverses_le fit.left) merged.left))))
    (fun closed origin reached =>
      let upper := report k.succ origin
      let lower := report k origin
      have shorten (weight : Int) (short : ShortGap step cost k.succ origin weight) :
          ShortGap step cost k origin weight :=
        short.elim fun _ existsFinish => existsFinish.elim fun _ witness =>
          archive_discrepancy_has_state_horizon step cost origin compare states listsStates
            (fun {initial} {segment} {atPair} {offset} {gap} firstRun cycle =>
              closed atPair (archiveReaches_follow step cost reached (record := initial) (gap := offset) firstRun)
                segment gap cycle)
            witness.right
      have enlarge (weight : Int) (short : ShortGap step cost k origin weight) :
          ShortGap step cost k.succ origin weight :=
        short.elim fun record rest => rest.elim fun finish witness =>
          let successor := (Nat.add_succ k Nat.zero).trans (congrArg Nat.succ (Nat.add_zero k))
          let extra := Eq.subst (motive := Nat.le k) successor (Nat.le_add_right k (Nat.succ Nat.zero))
          Exists.intro record (Exists.intro finish (And.intro (Nat.le_trans witness.left extra) witness.right))
      have also : Tight (ShortGap step cost k origin) (bounds edges k.succ origin) :=
        And.intro (shorten _ upper.left) (And.intro (shorten _ upper.right.left)
          (fun weight witness => upper.right.right weight (enlarge weight witness)))
      tight_bounds_unique also lower)

end Omega.Computability.ArchiveTables

namespace Omega.Computability.ArchiveTables
open Omega
universe u v w
variable {V : Type u} {A : Type v} {R : Type w}
variable (step : V → A → Option (PProd V R)) (cost : V → A → Int)

/-- A charge present at K+1 and absent at K has a nonzero closed segment in
    an attaining replay, reached in at most K total prefix and segment steps. -/
theorem archive_new_layer_extracts_nonzero_return
    (origin : PProd V V) (compare : ∀ x y : V, Or (Eq x y) (Not (Eq x y)))
    (zeroOrNot : ∀ i : Int, Or (Eq i Int.zero) (Not (Eq i Int.zero)))
    (states : List V) (all : ∀ v, Exists (fun j => Eq (archiveStartAt states j) (.some v)))
    (charge : Int) :
    let k := states.length.mul states.length.pred
    ShortGap step cost k.succ origin charge → Not (ShortGap step cost k origin charge) →
    Exists (fun pref : List (PProd A R) => Exists (fun segment : List (PProd A R) =>
      Exists (fun atPair : PProd V V => Exists (fun offset : Int => Exists (fun gap : Int =>
        And (Nat.le (pref.length.add segment.length) k)
          (And (archiveWeightedWalk step cost pref origin atPair offset)
            (And (archiveWeightedWalk step cost segment atPair atPair gap)
              (Not (Eq gap Int.zero))))))))) :=
  let k := states.length.mul states.length.pred
  let pool := archiveOrderedStatePairs states
  let size := archiveOrderedStatePairs_length states
  let Result := Exists (fun pref : List (PProd A R) => Exists (fun segment : List (PProd A R) =>
    Exists (fun atPair : PProd V V => Exists (fun offset : Int => Exists (fun gap : Int =>
      And (Nat.le (pref.length.add segment.length) k)
        (And (archiveWeightedWalk step cost pref origin atPair offset)
          (And (archiveWeightedWalk step cost segment atPair atPair gap)
            (Not (Eq gap Int.zero)))))))))
  fun later earlier => later.elim fun record existsFinish => existsFinish.elim fun finish evidence =>
    have enough : Nat.le pool.length record.length :=
      Eq.subst (motive := fun i => Nat.le i record.length) size.symm
        ((Arithmetic.le_or_lt record.length k).elim
          (fun short => False.elim (earlier (Exists.intro record (Exists.intro finish
            (And.intro short evidence.right))))) Arithmetic.le_of_lt)
    have each : ReplayCuts step cost record origin finish charge
        (fun current pref _ _ _ => Nat.le pref.length pool.length → Or Result (InPool current pool)) :=
      fun current pref _ offset _ _ reached tail sums within =>
        (compare current.fst current.snd).elim
          (fun same =>
            let gone := (archive_weighted_walk_from_same_state step cost same tail).right
            let sameCharge := (sums.trans ((congrArg offset.add gone).trans (Int.add_zero offset))).symm
            let valid := Eq.subst (motive := archiveWeightedWalk step cost pref origin current) sameCharge reached
            let short := Eq.subst (motive := Nat.le pref.length) size within
            False.elim (earlier (Exists.intro pref (Exists.intro current (And.intro short valid)))))
          (fun different => Or.inr ((archiveOrderedStatePairs_covers states current
            (all current.fst) (all current.snd) different).elim fun i found =>
              indexed_in_pool pool current i found))
    have extract : UseClosedSegment step cost (w := record) (x := origin) (z := finish) (d := charge)
        pool.length Result :=
      fun current pref _ offset _ split advance _ sums _ segment suffix weight suffixWeight
          loopSplit segmentWalk suffixWalk returnSum same nonempty within =>
        let cycle := Eq.subst (motive := fun p => archiveWeightedWalk step cost segment current p weight)
          same segmentWalk
        (zeroOrNot weight).elim
          (fun zero =>
            let rest := Eq.subst (motive := fun p => archiveWeightedWalk step cost suffix p finish suffixWeight)
              same suffixWalk
            let backOnly := returnSum.trans ((congrArg (fun x : Int => x.add suffixWeight) zero).trans
              (Int.zero_add suffixWeight))
            let joined := append_weighted_archive_walk step cost advance rest
            let sameCharge := (sums.trans (congrArg offset.add backOnly)).symm
            let cut := Eq.subst (motive := archiveWeightedWalk step cost (pref.append suffix) origin finish)
              sameCharge joined
            have smaller := deletingLoopShortens split loopSplit nonempty
            have fits := Nat.le_of_succ_le_succ (Nat.le_trans smaller evidence.left)
            False.elim (earlier (Exists.intro (pref.append suffix)
              (Exists.intro finish (And.intro fits cut)))))
          (fun nonzero =>
            let before := Eq.subst (motive := Nat.le (pref.length.add segment.length)) size within
            Exists.intro pref (Exists.intro segment (Exists.intro current (Exists.intro offset
              (Exists.intro weight (And.intro before (And.intro advance (And.intro cycle nonzero))))))))
    scanBoundaryPairs step cost Result record origin finish charge pool evidence.right enough each extract

end Omega.Computability.ArchiveTables
