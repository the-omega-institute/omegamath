/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchiveClockStartCutoff
public import OmegaMath.Computability.ArchiveClockWing
import all OmegaMath.Computability.ArchiveClockApproximation
import all OmegaMath.Computability.ArchiveClockSearch
import all OmegaMath.Computability.ArchiveClockWitness
import all OmegaMath.Computability.ArchiveClockPairBudget
import all OmegaMath.Computability.ArchiveClockWing

/-! Omega original.

The bound `1 + n(n-1)/2 - k(k-1)/2` for `k` allowed starts among `n` states is attained for all
`2 ≤ k ≤ n`, with the same seven action names and a constant reading. The states, the transitions
and the costs depend on `k` and `n`.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability
open Omega

/-! ### An ambiguous record of the required length -/

private abbrev wingAmbiguity {K N : Nat} (s t : ArchiveWing K N) (h : Nat) : Prop :=
  replayAmbiguityWithin archiveWingStep archiveWingCost (fun _ _ => Bool.true) s t h

private theorem ambiguityStep {K N h : Nat} {s t l r : ArchiveWing K N}
    (action : ArchiveWingAction)
    (hl : Eq (archiveWingStep s action) (Option.some ⟨l, Unit.unit⟩))
    (hr : Eq (archiveWingStep t action) (Option.some ⟨r, Unit.unit⟩))
    (same : Eq (archiveWingCost s action) (archiveWingCost t action))
    (found : wingAmbiguity l r h) : wingAmbiguity s t h.succ :=
  replayAmbiguityWithin_cons (entry := ⟨action, Unit.unit⟩) archiveWingStep archiveWingCost _
    (And.intro hl rfl) (And.intro hr rfl) same found

/-- A record of line actions as a record of the whole system. -/
private def lineRecord (record : List (PProd ArchiveLineAction Unit)) :
    List (PProd ArchiveWingAction Unit) :=
  List.map (fun e => ⟨.line e.fst, e.snd⟩) record

private theorem lineReplay {K N : Nat} (record : List (PProd ArchiveLineAction Unit)) :
    ∀ x : ArchiveLine N, Eq (replayArchiveClock (archiveWingStep (K := K)) archiveWingCost
        (fun _ _ => Bool.true) (lineRecord record) (.line x))
      (replayArchiveClock archiveLineStep archiveLineCost (fun _ _ => Bool.true) record x) :=
  List.rec (motive := fun record => ∀ x : ArchiveLine N,
      Eq (replayArchiveClock (archiveWingStep (K := K)) archiveWingCost
          (fun _ _ => Bool.true) (lineRecord record) (.line x))
        (replayArchiveClock archiveLineStep archiveLineCost (fun _ _ => Bool.true) record x))
    (fun _ => rfl)
    (fun entry rest ih x =>
      let after := fun (o : Option Int) => Option.map (archiveLineCost x entry.fst).add o
      Option.rec (motive := fun o => Eq
          (Option.casesOn (motive := fun _ => Option Int)
            (archiveWingGo (ArchiveWing.line (K := K)) o) Option.none (fun next =>
              after (replayArchiveClock (archiveWingStep (K := K)) archiveWingCost
                (fun _ _ => Bool.true) (lineRecord rest) next.fst)))
          (Option.casesOn (motive := fun _ => Option Int) o Option.none (fun next =>
            after (replayArchiveClock archiveLineStep archiveLineCost (fun _ _ => Bool.true)
              rest next.fst))))
        rfl (fun next => congrArg after (ih next.fst)) (archiveLineStep x entry.fst)) record

private theorem lineAmbiguity {K N h : Nat} {x y : ArchiveLine N}
    (found : replayAmbiguityWithin archiveLineStep archiveLineCost (fun _ _ => Bool.true) x y h) :
    wingAmbiguity (K := K) (.line x) (.line y) h :=
  found.elim fun record hr => hr.elim fun a ha => ha.elim fun b h =>
    Exists.intro (lineRecord record) (Exists.intro a (Exists.intro b (And.intro
      (Eq.subst (motive := fun n => Nat.le n _) (List.length_map (as := record) _).symm h.left)
      (And.intro ((lineReplay record x).trans h.right.left)
        (And.intro ((lineReplay record y).trans h.right.right.left) h.right.right.right)))))

/-- On a line with at least two places the two ends have an ambiguous record. -/
private theorem endsAmbiguity (M : Nat) : replayAmbiguityWithin
    (archiveLineStep (N := M.succ)) archiveLineCost (fun _ _ => Bool.true)
    (archiveLineBottom M.succ) (ArchiveLine.mk M.succ Nat.zero rfl)
    (archiveStatePairBudget M.succ.succ) :=
  let bottom := archiveLineBottom M.succ
  let top := ArchiveLine.mk M.succ Nat.zero rfl
  let Found := fun x y => replayAmbiguityWithin (archiveLineStep (N := M.succ)) archiveLineCost
    (fun _ _ => Bool.true) x y (archiveStatePairBudget M.succ.succ)
  have differ {x : ArchiveLine M.succ} (h : Found x x) : Found bottom top :=
    ((replayAmbiguityWithin_iff _ _ _ x x _).mp h).elim fun _ hr =>
      False.elim (archiveReplaysDiffer_ne _ _ _ hr.right rfl)
  (archive_line_attains_pair_budget M).left.elim fun x hx => hx.elim fun _ hy =>
  (allowedIsEnd hy.left).elim
    (fun ex => (allowedIsEnd hy.right.left).elim
      (fun ey => differ (Eq.subst (motive := Found x) (ey.symm.trans ex) hy.right.right))
      (fun ey => Eq.subst (motive := fun z => Found z top) ex.symm
        (Eq.subst (motive := Found x) ey.symm hy.right.right)))
    (fun ex => (allowedIsEnd hy.right.left).elim
      (fun ey => replayAmbiguityWithin_symm _ _ _
        (Eq.subst (motive := fun z => Found z bottom) ex.symm
          (Eq.subst (motive := Found x) ey.symm hy.right.right)))
      (fun ey => differ (Eq.subst (motive := Found x) (ey.symm.trans ex) hy.right.right)))

/-- From the two top places the line is entered at its ends. -/
private theorem topsAmbiguity (K N : Nat) : wingAmbiguity
    (.wing (ArchiveLine.mk K.succ Nat.zero rfl)) (.line (ArchiveLine.mk N Nat.zero rfl))
    (archiveStatePairBudget N.succ).succ :=
  Nat.casesOn (motive := fun N => wingAmbiguity
      (.wing (ArchiveLine.mk K.succ Nat.zero rfl)) (.line (ArchiveLine.mk N Nat.zero rfl))
      (archiveStatePairBudget N.succ).succ) N
    (replayAmbiguityWithin_single (entry := ⟨.line .compare, Unit.unit⟩) archiveWingStep
      archiveWingCost _ (And.intro rfl rfl) (And.intro rfl rfl)
      (fun same => Nat.succ_ne_zero Nat.zero (Int.ofNat_inj.mp same)))
    (fun M => ambiguityStep .enter rfl rfl rfl (lineAmbiguity (endsAmbiguity M)))

/-- From a wing place with `v` places above and a line place with `u` places above. -/
private theorem wingLineAmbiguity (K N u : Nat) : ∀ (b : Nat) (hb : Eq (b.add u) N) (v p : Nat)
    (hp : Eq (p.add v) K.succ), wingAmbiguity (.wing (ArchiveLine.mk p v hp))
      (.line (ArchiveLine.mk b u hb))
      ((((archiveStatePairBudget N.succ).add (K.succ.succ.mul u)).add v).succ) :=
  let T := fun u => ∀ (b : Nat) (hb : Eq (b.add u) N) (v p : Nat) (hp : Eq (p.add v) K.succ),
    wingAmbiguity (.wing (ArchiveLine.mk p v hp)) (.line (ArchiveLine.mk b u hb))
      ((((archiveStatePairBudget N.succ).add (K.succ.succ.mul u)).add v).succ)
  have along (u b : Nat) (hb : Eq (b.add u) N)
      (base : ∀ hp : Eq (K.succ.add Nat.zero) K.succ, wingAmbiguity
        (.wing (ArchiveLine.mk K.succ Nat.zero hp)) (.line (ArchiveLine.mk b u hb))
        ((archiveStatePairBudget N.succ).add (K.succ.succ.mul u)).succ) (v : Nat) :
      ∀ (p : Nat) (hp : Eq (p.add v) K.succ), wingAmbiguity (.wing (ArchiveLine.mk p v hp))
        (.line (ArchiveLine.mk b u hb))
        ((((archiveStatePairBudget N.succ).add (K.succ.succ.mul u)).add v).succ) :=
    Nat.rec (motive := fun v => ∀ (p : Nat) (hp : Eq (p.add v) K.succ),
        wingAmbiguity (.wing (ArchiveLine.mk p v hp)) (.line (ArchiveLine.mk b u hb))
          ((((archiveStatePairBudget N.succ).add (K.succ.succ.mul u)).add v).succ))
      (fun p hp => Eq.subst (motive := fun a : ArchiveLine K.succ => wingAmbiguity (.wing a)
          (.line (ArchiveLine.mk b u hb))
          ((archiveStatePairBudget N.succ).add (K.succ.succ.mul u)).succ)
        (ArchiveLine.ext (x := ArchiveLine.mk K.succ Nat.zero rfl)
          (y := ArchiveLine.mk p Nat.zero hp) hp.symm) (base rfl))
      (fun _ ih p _ => ambiguityStep .next rfl rfl rfl (ih p.succ _)) v
  Nat.rec (motive := T)
    (fun b hb => along Nat.zero b hb (fun _ => Eq.subst
      (motive := fun x : ArchiveLine N => wingAmbiguity
        (.wing (ArchiveLine.mk K.succ Nat.zero rfl)) (.line x)
        (archiveStatePairBudget N.succ).succ)
      (ArchiveLine.ext (x := ArchiveLine.mk N Nat.zero rfl)
        (y := ArchiveLine.mk b Nat.zero hb) hb.symm) (topsAmbiguity K N)))
    (fun u ih b hb => along u.succ b hb (fun _ =>
      ambiguityStep (.line .up) rfl rfl rfl
        (Eq.subst (motive := wingAmbiguity _ _)
          (Nat.add_assoc (archiveStatePairBudget N.succ) (K.succ.succ.mul u) K.succ.succ)
          (ih b.succ ((Nat.succ_add b u).trans hb) K.succ Nat.zero (Nat.zero_add K.succ))))) u

private theorem wingCountBudget (K N : Nat) :
    Eq (((archiveStatePairBudget N.succ).add (K.succ.mul N)).add K).succ
      ((K.succ.mul N.succ).add (archiveStatePairBudget N.succ)) :=
  (Nat.add_assoc (archiveStatePairBudget N.succ) (K.succ.mul N) K.succ).trans
    (Nat.add_comm (archiveStatePairBudget N.succ) (K.succ.mul N.succ))

/-- With `k = K + 2` wing places and `m = N + 1` line places, some record of length at most
    `1 + km + m(m-1)/2` is ambiguous. -/
theorem archive_wing_ambiguity (K N : Nat) :
    allowedReplayAmbiguityWithin (archiveWingStep (K := K.succ) (N := N)) archiveWingCost
      (fun _ _ => Bool.true) (archiveWingAllowed K.succ N)
      ((K.succ.succ.mul N.succ).add (archiveStatePairBudget N.succ)).succ :=
  Exists.intro (.wing (archiveLineBottom K.succ))
    (Exists.intro (.wing (ArchiveLine.mk K.succ Nat.zero rfl))
      (And.intro (archiveWing_allowed _) (And.intro (archiveWing_allowed _)
        (ambiguityStep .enter rfl rfl rfl
          (Eq.subst (motive := wingAmbiguity _ _) (wingCountBudget K.succ N)
            (wingLineAmbiguity K N N Nat.zero (Nat.zero_add N) K.succ Nat.zero
              (Nat.zero_add K.succ)))))))

/-! ### The bound is best possible -/

/-- The pairs of distinct elements of a disjoint union. -/
private theorem budgetSum (k m : Nat) : Eq (archiveStatePairBudget (k.add m))
    ((archiveStatePairBudget k).add ((k.mul m).add (archiveStatePairBudget m))) :=
  Nat.rec (motive := fun m => Eq (archiveStatePairBudget (k.add m))
      ((archiveStatePairBudget k).add ((k.mul m).add (archiveStatePairBudget m)))) rfl
    (fun m ih =>
      let b := archiveStatePairBudget
      have inner : Eq ((k.add m).add ((k.mul m).add (b m)))
          ((k.mul m.succ).add (b m.succ)) :=
        (Nat.add_assoc k m _).trans ((congrArg k.add (Nat.add_left_comm m (k.mul m) (b m))).trans
          ((Nat.add_assoc k (k.mul m) (m.add (b m))).symm.trans
            (congrArg (fun z : Nat => z.add (m.add (b m))) (Nat.add_comm k (k.mul m)))))
      (congrArg (k.add m).add ih).trans ((Nat.add_left_comm (k.add m) (b k) _).trans
        (congrArg (b k).add inner))) m

private theorem wingStates_mem {K N : Nat} (s : ArchiveWing K N) :
    List.Mem s (archiveWingStates K N) :=
  List.mem_append.mpr (ArchiveWing.casesOn (motive := fun s => Or
      (List.Mem s (archiveWingStarts K N))
      (List.Mem s (List.map ArchiveWing.line (archiveLinePlaces N)))) s
    (fun a => Or.inl (List.mem_map.mpr
      (Exists.intro a (And.intro (archiveLinePlaces_mem a) rfl))))
    (fun x => Or.inr (List.mem_map.mpr
      (Exists.intro x (And.intro (archiveLinePlaces_mem x) rfl)))))

private theorem wingStates_nodup (K N : Nat) : (archiveWingStates K N).Nodup :=
  List.nodup_append.mpr (And.intro (archiveWingStarts_nodup K N) (And.intro
    (List.Pairwise.map ArchiveWing.line (fun x _ differ same => differ
      (congrArg (fun s : ArchiveWing K N => ArchiveWing.casesOn (motive := fun _ => ArchiveLine N) s
        (fun _ => x) (fun y => y)) same)) (archiveLinePlaces_nodup N))
    (fun _ hs _ ht same => (List.mem_map.mp hs).elim fun _ ha => (List.mem_map.mp ht).elim
      fun _ hx => Eq.subst (motive := fun s : ArchiveWing K N => ArchiveWing.casesOn
        (motive := fun _ => Prop) s (fun _ => True) (fun _ => False))
        (ha.right.trans (same.trans hx.right.symm)) True.intro)))

/-- The system for the case that all states are allowed starts: every action keeps the state. -/
private def archiveStillStep {K : Nat} (x : ArchiveLine K) (_action : ArchiveWingAction) :
    Option (PProd (ArchiveLine K) Unit) := Option.some ⟨x, Unit.unit⟩

/-- Every action is free at the lowest place and costs one elsewhere. -/
private def archiveStillCost {K : Nat} (x : ArchiveLine K) (_action : ArchiveWingAction) : Int :=
  Nat.casesOn (motive := fun _ => Int) x.below Int.zero (fun _ => Int.one)

private theorem stillAttains (K : Nat) :
    And (allowedReplayAmbiguityWithin (archiveStillStep (K := K.succ)) archiveStillCost
        (fun _ _ => Bool.true) (fun x => Exists (fun i =>
          Eq (archiveStartAt (archiveLinePlaces K.succ) i) (Option.some x))) Nat.zero.succ)
      (Not (allowedReplayAmbiguityWithin (archiveStillStep (K := K.succ)) archiveStillCost
        (fun _ _ => Bool.true) (fun x => Exists (fun i =>
          Eq (archiveStartAt (archiveLinePlaces K.succ) i) (Option.some x))) Nat.zero)) :=
  And.intro
    (Exists.intro (archiveLineBottom K.succ) (Exists.intro (ArchiveLine.mk K.succ Nat.zero rfl)
      (And.intro (archiveLinePlaces_complete _) (And.intro (archiveLinePlaces_complete _)
        (replayAmbiguityWithin_single (entry := ⟨.next, Unit.unit⟩) archiveStillStep
          archiveStillCost _ (And.intro rfl rfl) (And.intro rfl rfl)
          (fun same => Nat.succ_ne_zero Nat.zero (Int.ofNat_inj.mp same).symm))))))
    (fun found => found.elim fun x hx => hx.elim fun y hy =>
      zero_budget_no_ambiguity archiveStillStep archiveStillCost _ x y hy.right.right)

/-- The cutoff, counted by the pairs outside the allowed starts. -/
private theorem cutoffCount (k m : Nat) : Eq
    ((archiveStatePairBudget (k.add m)).sub (archiveStatePairBudget k))
    ((k.mul m).add (archiveStatePairBudget m)) :=
  (congrArg (fun z : Nat => z.sub (archiveStatePairBudget k)) (budgetSum k m)).trans
    (Nat.add_sub_cancel_left _ _)

/-- For all `2 ≤ k ≤ n`, seven actions and a constant reading, some system has exactly `n` states
    and exactly `k` allowed starts, both listed without repetition, and its shortest ambiguous
    record has length exactly `1 + n(n-1)/2 - k(k-1)/2`. The seven action names are always the same,
    and the states, the transitions and the costs depend on `k` and `n`. So the bound for a given
    number of allowed starts cannot be improved. -/
theorem seven_actions_attain_start_cutoff (n k : Nat) (two : Nat.le Nat.zero.succ.succ k)
    (fits : Nat.le k n) :
    Exists (fun State : Type => Exists (fun step : State → ArchiveWingAction →
        Option (PProd State Unit) => Exists (fun cost : State → ArchiveWingAction → Int =>
      Exists (fun starts : List State => Exists (fun states : List State =>
        And (∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x)))
          (And (∀ i j x, Eq (archiveStartAt states i) (Option.some x) →
              Eq (archiveStartAt states j) (Option.some x) → Eq i j)
            (And (Eq states.length n)
          (And (∀ i j x, Eq (archiveStartAt starts i) (Option.some x) →
              Eq (archiveStartAt starts j) (Option.some x) → Eq i j)
            (And (Eq starts.length k)
            (And (allowedReplayAmbiguityWithin step cost (fun _ _ => Bool.true)
                (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
                ((archiveStatePairBudget n).sub (archiveStatePairBudget k)).succ)
              (Not (allowedReplayAmbiguityWithin step cost (fun _ _ => Bool.true)
                (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
                ((archiveStatePairBudget n).sub (archiveStatePairBudget k)))))))))))))) :=
  let Goal := fun n k : Nat => Exists (fun State : Type => Exists (fun step : State →
      ArchiveWingAction → Option (PProd State Unit) => Exists (fun cost : State →
        ArchiveWingAction → Int =>
      Exists (fun starts : List State => Exists (fun states : List State =>
        And (∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x)))
          (And (∀ i j x, Eq (archiveStartAt states i) (Option.some x) →
              Eq (archiveStartAt states j) (Option.some x) → Eq i j)
            (And (Eq states.length n)
          (And (∀ i j x, Eq (archiveStartAt starts i) (Option.some x) →
              Eq (archiveStartAt starts j) (Option.some x) → Eq i j)
            (And (Eq starts.length k)
            (And (allowedReplayAmbiguityWithin step cost (fun _ _ => Bool.true)
                (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
                ((archiveStatePairBudget n).sub (archiveStatePairBudget k)).succ)
              (Not (allowedReplayAmbiguityWithin step cost (fun _ _ => Bool.true)
                (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
                ((archiveStatePairBudget n).sub (archiveStatePairBudget k))))))))))))))
  have all (K m : Nat) : Goal (K.succ.succ.add m) K.succ.succ :=
    Nat.casesOn (motive := fun m => Goal (K.succ.succ.add m) K.succ.succ) m
      (let count := (Nat.sub_self (archiveStatePairBudget K.succ.succ)).symm
       Exists.intro (ArchiveLine K.succ) (Exists.intro archiveStillStep (Exists.intro
        archiveStillCost (Exists.intro (archiveLinePlaces K.succ) (Exists.intro
          (archiveLinePlaces K.succ) (And.intro archiveLinePlaces_complete (And.intro
            archiveLinePlaces_injective (And.intro (archiveLinePlaces_length K.succ) (And.intro
              archiveLinePlaces_injective (And.intro (archiveLinePlaces_length K.succ) (And.intro
                (Eq.subst (motive := fun h : Nat => allowedReplayAmbiguityWithin _ _ _ _ h.succ)
                  count (stillAttains K).left)
                (Eq.subst (motive := fun h : Nat => Not (allowedReplayAmbiguityWithin _ _ _ _ h))
                  count (stillAttains K).right))))))))))))
      (fun N =>
        let count := (cutoffCount K.succ.succ N.succ).symm
        let wings : Eq (archiveWingStarts K.succ N).length K.succ.succ :=
          (List.length_map _).trans (archiveLinePlaces_length K.succ)
        Exists.intro (ArchiveWing K.succ N) (Exists.intro archiveWingStep (Exists.intro
          archiveWingCost (Exists.intro (archiveWingStarts K.succ N) (Exists.intro
            (archiveWingStates K.succ N) (And.intro
              (fun s => (archiveStartAt_mem_iff s _).mp (wingStates_mem s))
              (And.intro ((archiveStartAt_nodup_iff _).mp (wingStates_nodup K.succ N)) (And.intro
                (List.length_append.trans (Eq.map₂ Nat.add wings
                  ((List.length_map _).trans (archiveLinePlaces_length N))))
                (And.intro ((archiveStartAt_nodup_iff _).mp (archiveWingStarts_nodup K.succ N))
                  (And.intro wings (And.intro
                  (Eq.subst (motive := fun h : Nat => allowedReplayAmbiguityWithin _ _ _ _ h.succ)
                    count (archive_wing_ambiguity K N))
                  (Eq.subst (motive := fun h : Nat => Not
                      (allowedReplayAmbiguityWithin _ _ _ _ h))
                    count (archive_wing_no_short_ambiguity K.succ N)))))))))))))
  (Nat.le.dest two).elim fun K hk => (Nat.le.dest fits).elim fun m hm =>
    have places : Eq K.succ.succ k :=
      ((Nat.succ_add Nat.zero.succ K).trans (congrArg Nat.succ ((Nat.succ_add Nat.zero K).trans
        (congrArg Nat.succ (Nat.zero_add K))))).symm.trans hk
    Eq.subst (motive := fun n => Goal n k) hm
      (Eq.subst (motive := fun k : Nat => Goal (k.add m) k) places (all K m))

/-! ### Repeated starts -/

/-- The bound for `k` starts needs `k` different starts. With three states, and the starts 0, 0
    and 1 listed as three entries, some record is ambiguous, but none as short as the bound would
    give for `k = 3`. -/
theorem repeated_start_exceeds_start_cutoff :
    let starts : List ArchiveTriple := List.cons .first archiveTripleStarts
    let allowed := fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x))
    And (allowedReplayAmbiguityWithin archiveTripleStep archiveTripleCost (fun _ _ => Bool.true)
        allowed Nat.zero.succ.succ.succ)
      (Not (allowedReplayAmbiguityWithin archiveTripleStep archiveTripleCost
        (fun _ _ => Bool.true) allowed ((archiveStatePairBudget archiveTripleList.length).sub
          (archiveStatePairBudget starts.length)).succ)) :=
  let short := archive_triple_shortest_ambiguity
  And.intro
    (Exists.intro .first (Exists.intro .second (And.intro (Exists.intro Nat.zero rfl)
      (And.intro (Exists.intro Nat.zero.succ.succ rfl) (Exists.intro archiveTripleRecord
        (Exists.intro Int.zero (Exists.intro Int.one (And.intro (Nat.le_refl _)
          (And.intro short.left.left (And.intro short.left.right
            (fun same => Nat.succ_ne_zero Nat.zero (Int.ofNat_inj.mp same).symm)))))))))))
    (fun found => short.right (found.elim fun x hx => hx.elim fun y hy =>
      have once {z : ArchiveTriple} (h : Exists (fun i => Eq (archiveStartAt
          (List.cons ArchiveTriple.first archiveTripleStarts) i) (Option.some z))) :
          Exists (fun i => Eq (archiveStartAt archiveTripleStarts i) (Option.some z)) :=
        h.elim fun i => Nat.casesOn (motive := fun i => Eq (archiveStartAt
            (List.cons ArchiveTriple.first archiveTripleStarts) i) (Option.some z) →
            Exists (fun i => Eq (archiveStartAt archiveTripleStarts i) (Option.some z))) i
          (fun h => Exists.intro Nat.zero h) (fun i h => Exists.intro i h)
      Exists.intro x (Exists.intro y (And.intro (once hy.left) (And.intro (once hy.right.left)
        (replayAmbiguityWithin_mono _ _ _ (Nat.le.step (Nat.le_refl _)) hy.right.right))))))

end Omega.Computability
