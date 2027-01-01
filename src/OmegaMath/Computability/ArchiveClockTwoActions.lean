/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchiveClockRing
public import OmegaMath.Computability.ArchiveClockListing
import all OmegaMath.Computability.ArchiveClockApproximation
import all OmegaMath.Computability.ArchiveClockSearch

/-! Omega original.

For every `n ≥ 2` two actions that are legal in every state and only permute the `n` states suffice
to reach the bound `n(n-1)/2` on the length of a shortest ambiguous record. The readings of one of
the two actions depend on the state.

For odd `n` the states form a ring. For even `n` one state is added that the turn keeps.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability
open Omega
open Omega.FiniteOrbit (orbit orbit_add)

section Shift
variable {H : Nat}

/-! ### An odd number of states -/

/-- Shift the lower line and the centre cyclically, and also the upper line. -/
def archiveRingShift (s : ArchiveRing H) : ArchiveRing H :=
  ArchiveRing.casesOn (motive := fun _ => ArchiveRing H) s
    (fun x => archiveRaise x .centre .lower) (.lower (archiveLineBottom H))
    (fun x => archiveRaise x (.upper (archiveLineBottom H)) .upper)

private def ringUnshift (s : ArchiveRing H) : ArchiveRing H :=
  ArchiveRing.casesOn (motive := fun _ => ArchiveRing H) s
    (fun x => archiveDrop x .centre .lower) (.lower (archiveLineTop H))
    (fun x => archiveDrop x (.upper (archiveLineTop H)) .upper)

private theorem unshift_shift (s : ArchiveRing H) : Eq (ringUnshift (archiveRingShift s)) s :=
  ArchiveRing.casesOn (motive := fun s => Eq (ringUnshift (archiveRingShift s)) s) s
    (archiveLine_byRaise rfl (fun _ _ _ => rfl)) rfl (archiveLine_byRaise rfl (fun _ _ _ => rfl))

private theorem shift_unshift (s : ArchiveRing H) : Eq (archiveRingShift (ringUnshift s)) s :=
  ArchiveRing.casesOn (motive := fun s => Eq (archiveRingShift (ringUnshift s)) s) s
    (archiveLine_byDrop rfl (fun _ _ _ => rfl)) rfl (archiveLine_byDrop rfl (fun _ _ _ => rfl))

/-- Only the highest state of the upper line costs one. -/
def archiveRingCharge (s : ArchiveRing H) : Int :=
  ArchiveRing.casesOn (motive := fun _ => Int) s (fun _ => Int.zero) Int.zero
    (fun x => archiveRaise x Int.one (fun _ => Int.zero))

private theorem ringPairs (j : Nat) : ∀ (i : Nat) (h : Eq (j.add i) H),
    And (Eq (orbit archiveRingShift (.lower (archiveLineBottom H)) j)
        (ArchiveRing.lower ⟨j, i, h⟩))
      (Eq (orbit archiveRingShift (.upper (archiveLineBottom H)) j)
        (ArchiveRing.upper ⟨j, i, h⟩)) :=
  Nat.rec (motive := fun j => ∀ (i : Nat) (h : Eq (j.add i) H),
      And (Eq (orbit archiveRingShift (.lower (archiveLineBottom H)) j)
          (ArchiveRing.lower ⟨j, i, h⟩))
        (Eq (orbit archiveRingShift (.upper (archiveLineBottom H)) j)
          (ArchiveRing.upper ⟨j, i, h⟩)))
    (fun _ _ => And.intro (congrArg ArchiveRing.lower (ArchiveLine.ext rfl))
      (congrArg ArchiveRing.upper (ArchiveLine.ext rfl)))
    (fun j ih i h =>
      let before := ih i.succ ((Nat.succ_add j i).symm.trans h)
      And.intro (congrArg archiveRingShift before.left)
        (congrArg archiveRingShift before.right)) j

/-- A property of the marked pair with index `j ≤ H`. -/
private theorem ringPair_of {P : ArchiveRing H → ArchiveRing H → Prop} (j i : Nat)
    (h : Eq (j.add i) H) (holds : P (.lower ⟨j, i, h⟩) (.upper ⟨j, i, h⟩)) :
    P (orbit archiveRingShift (.lower (archiveLineBottom H)) j)
      (orbit archiveRingShift (.upper (archiveLineBottom H)) j) :=
  let pair := ringPairs j i h
  Eq.subst (motive := fun x => P x _) pair.left.symm
    (Eq.subst (motive := P _) pair.right.symm holds)

private theorem ringLaws (H : Nat) : ArchiveRotorLaws (archiveRingTurn (H := H)) archiveRingShift
    archiveRingMark archiveRingCharge (.lower (archiveLineBottom H)) (.upper (archiveLineBottom H))
    (H.succ.add H.succ) H where
  returns := archiveRing_returns
  marked j inside := (Nat.le.dest inside).elim fun i h =>
    ringPair_of (P := fun x y => Eq (archiveRingMark x) (archiveRingMark y)) j i h rfl
  alone j inside t small := (Nat.le.dest inside).elim fun i h =>
    ringPair_of (P := fun x y => Eq (archiveRingMark (orbit archiveRingTurn x t.succ))
        (archiveRingMark (orbit archiveRingTurn y t.succ)) →
        Or (Eq (orbit archiveRingTurn x t.succ) (orbit archiveRingTurn y t.succ))
          (Eq t (H.succ.add H.succ))) j i h (archiveRing_alone _ _ rfl t small)
  free j more := (Nat.le.dest more).elim fun i h =>
    ringPair_of (P := fun x y => Eq (archiveRingCharge x) (archiveRingCharge y)) j i.succ
      ((Nat.succ_add j i).symm.trans h) rfl
  charged := ringPair_of (P := fun x y => Not (Eq (archiveRingCharge x) (archiveRingCharge y)))
    H Nat.zero rfl (fun same => Nat.succ_ne_zero Nat.zero (Int.ofNat_inj.mp same).symm)

/-! ### An even number of states -/

/-- Turn the ring and keep the added state. -/
def archiveRingTurnMore (s : Option (ArchiveRing H)) : Option (ArchiveRing H) :=
  Option.map archiveRingTurn s

/-- Shift the lower line and the centre cyclically, and also the upper line with the added
    state. -/
def archiveRingShiftMore (s : Option (ArchiveRing H)) : Option (ArchiveRing H) :=
  Option.casesOn (motive := fun _ => Option (ArchiveRing H)) s
    (Option.some (.upper (archiveLineBottom H)))
    (fun s => ArchiveRing.casesOn (motive := fun _ => Option (ArchiveRing H)) s
      (fun x => archiveRaise x (Option.some .centre) (fun y => Option.some (.lower y)))
      (Option.some (.lower (archiveLineBottom H)))
      (fun x => archiveRaise x Option.none (fun y => Option.some (.upper y))))

private def unshiftMore (s : Option (ArchiveRing H)) : Option (ArchiveRing H) :=
  Option.casesOn (motive := fun _ => Option (ArchiveRing H)) s
    (Option.some (.upper (archiveLineTop H)))
    (fun s => ArchiveRing.casesOn (motive := fun _ => Option (ArchiveRing H)) s
      (fun x => archiveDrop x (Option.some .centre) (fun y => Option.some (.lower y)))
      (Option.some (.lower (archiveLineTop H)))
      (fun x => archiveDrop x Option.none (fun y => Option.some (.upper y))))

private theorem unshift_shiftMore (s : Option (ArchiveRing H)) :
    Eq (unshiftMore (archiveRingShiftMore s)) s :=
  Option.casesOn (motive := fun s => Eq (unshiftMore (archiveRingShiftMore s)) s) s rfl
    (fun s => ArchiveRing.casesOn (motive := fun s =>
        Eq (unshiftMore (archiveRingShiftMore (Option.some s))) (Option.some s)) s
      (archiveLine_byRaise rfl (fun _ _ _ => rfl)) rfl
      (archiveLine_byRaise rfl (fun _ _ _ => rfl)))

private theorem shift_unshiftMore (s : Option (ArchiveRing H)) :
    Eq (archiveRingShiftMore (unshiftMore s)) s :=
  Option.casesOn (motive := fun s => Eq (archiveRingShiftMore (unshiftMore s)) s) s rfl
    (fun s => ArchiveRing.casesOn (motive := fun s =>
        Eq (archiveRingShiftMore (unshiftMore (Option.some s))) (Option.some s)) s
      (archiveLine_byDrop rfl (fun _ _ _ => rfl)) rfl
      (archiveLine_byDrop rfl (fun _ _ _ => rfl)))

/-- The added state carries the mark of the centre. -/
def archiveRingMarkMore (s : Option (ArchiveRing H)) : Nat :=
  Option.casesOn (motive := fun _ => Nat) s H.succ archiveRingMark

/-- Only the added state costs one. -/
def archiveRingChargeMore (s : Option (ArchiveRing H)) : Int :=
  Option.casesOn (motive := fun _ => Int) s Int.one (fun _ => Int.zero)

private theorem turnMore_some (s : ArchiveRing H) (t : Nat) :
    Eq (orbit archiveRingTurnMore (Option.some s) t)
      (Option.some (orbit archiveRingTurn s t)) :=
  Nat.rec (motive := fun t => Eq (orbit archiveRingTurnMore (Option.some s) t)
    (Option.some (orbit archiveRingTurn s t))) rfl
    (fun _ ih => congrArg archiveRingTurnMore ih) t

private theorem turnMore_none (t : Nat) :
    Eq (orbit archiveRingTurnMore (Option.none (α := ArchiveRing H)) t) Option.none :=
  Nat.rec (motive := fun t => Eq (orbit archiveRingTurnMore
    (Option.none (α := ArchiveRing H)) t) Option.none) rfl
    (fun _ ih => congrArg archiveRingTurnMore ih) t

private theorem morePairs (j : Nat) : ∀ (i : Nat) (h : Eq (j.add i) H),
    And (Eq (orbit archiveRingShiftMore (Option.some (.lower (archiveLineBottom H))) j)
        (Option.some (ArchiveRing.lower ⟨j, i, h⟩)))
      (Eq (orbit archiveRingShiftMore (Option.some (.upper (archiveLineBottom H))) j)
        (Option.some (ArchiveRing.upper ⟨j, i, h⟩))) :=
  Nat.rec (motive := fun j => ∀ (i : Nat) (h : Eq (j.add i) H),
      And (Eq (orbit archiveRingShiftMore (Option.some (.lower (archiveLineBottom H))) j)
          (Option.some (ArchiveRing.lower ⟨j, i, h⟩)))
        (Eq (orbit archiveRingShiftMore (Option.some (.upper (archiveLineBottom H))) j)
          (Option.some (ArchiveRing.upper ⟨j, i, h⟩))))
    (fun _ _ => And.intro
      (congrArg (fun x => Option.some (ArchiveRing.lower x)) (ArchiveLine.ext rfl))
      (congrArg (fun x => Option.some (ArchiveRing.upper x)) (ArchiveLine.ext rfl)))
    (fun j ih i h =>
      let before := ih i.succ ((Nat.succ_add j i).symm.trans h)
      And.intro (congrArg archiveRingShiftMore before.left)
        (congrArg archiveRingShiftMore before.right)) j

/-- A property of the marked pair with index `j ≤ H + 1`. The last one is the centre with the added
    state. -/
private theorem morePair_of {P : Option (ArchiveRing H) → Option (ArchiveRing H) → Prop} (j : Nat)
    (inside : Nat.le j H.succ)
    (holds : ∀ (i : Nat) (h : Eq (j.add i) H),
      P (Option.some (.lower ⟨j, i, h⟩)) (Option.some (.upper ⟨j, i, h⟩)))
    (last : Eq j H.succ → P (Option.some .centre) Option.none) :
    P (orbit archiveRingShiftMore (Option.some (.lower (archiveLineBottom H))) j)
      (orbit archiveRingShiftMore (Option.some (.upper (archiveLineBottom H))) j) :=
  (Nat.eq_or_lt_of_le inside).elim
    (fun full =>
      let pair := morePairs H Nat.zero rfl
      Eq.subst (motive := fun j : Nat =>
          P (orbit archiveRingShiftMore (Option.some (.lower (archiveLineBottom H))) j)
            (orbit archiveRingShiftMore (Option.some (.upper (archiveLineBottom H))) j))
        full.symm
        (Eq.subst (motive := fun x => P x _) (congrArg archiveRingShiftMore pair.left).symm
          (Eq.subst (motive := P _) (congrArg archiveRingShiftMore pair.right).symm (last full))))
    (fun more => (Nat.le.dest (Nat.le_of_lt_succ more)).elim fun i h =>
      let pair := morePairs j i h
      Eq.subst (motive := fun x => P x _) pair.left.symm
        (Eq.subst (motive := P _) pair.right.symm (holds i h)))

private theorem moreLaws (H : Nat) : ArchiveRotorLaws (archiveRingTurnMore (H := H))
    archiveRingShiftMore archiveRingMarkMore archiveRingChargeMore
    (Option.some (.lower (archiveLineBottom H))) (Option.some (.upper (archiveLineBottom H)))
    (H.succ.add H.succ) H.succ where
  returns s := Option.casesOn (motive := fun s =>
      Eq (orbit archiveRingTurnMore s (H.succ.add H.succ).succ) s) s (turnMore_none _)
    (fun s => (turnMore_some s _).trans (congrArg Option.some (archiveRing_returns s)))
  marked j inside := morePair_of (P := fun x y => Eq (archiveRingMarkMore x)
    (archiveRingMarkMore y)) j inside (fun _ _ => rfl) (fun _ => rfl)
  alone j inside t small :=
    let T := fun s : Option (ArchiveRing H) => orbit archiveRingTurnMore s t.succ
    morePair_of (P := fun x y => Eq (archiveRingMarkMore (T x)) (archiveRingMarkMore (T y)) →
        Or (Eq (T x) (T y)) (Eq t (H.succ.add H.succ))) j inside
      (fun i h =>
        let x := ArchiveRing.lower ⟨j, i, h⟩
        let y := ArchiveRing.upper ⟨j, i, h⟩
        Eq.subst (motive := fun a => Eq (archiveRingMarkMore a) (archiveRingMarkMore
            (T (Option.some y))) → Or (Eq a (T (Option.some y))) (Eq t (H.succ.add H.succ)))
          (turnMore_some x t.succ).symm
          (Eq.subst (motive := fun b => Eq (archiveRingMarkMore (Option.some
              (orbit archiveRingTurn x t.succ))) (archiveRingMarkMore b) →
              Or (Eq (Option.some (orbit archiveRingTurn x t.succ)) b)
                (Eq t (H.succ.add H.succ))) (turnMore_some y t.succ).symm
            (fun marks => (archiveRing_alone _ _ rfl t small marks).elim
              (fun same => Or.inl (congrArg Option.some same)) Or.inr)))
      (fun _ marks => Or.inr (archiveRing_centre_alone t small
        ((congrArg archiveRingMarkMore (turnMore_some .centre t.succ)).symm.trans
          (marks.trans (congrArg archiveRingMarkMore (turnMore_none t.succ))))))
  free j more := morePair_of (P := fun x y => Eq (archiveRingChargeMore x)
      (archiveRingChargeMore y)) j (Nat.le_of_lt more) (fun _ _ => rfl)
    (fun last => False.elim (Nat.lt_irrefl _ (Eq.subst (motive := fun j : Nat => Nat.lt j H.succ)
      last more)))
  charged := morePair_of (P := fun x y => Not (Eq (archiveRingChargeMore x)
      (archiveRingChargeMore y))) H.succ (Nat.le_refl _)
    (fun i h => False.elim (Nat.not_le_of_lt (Nat.lt_succ_self H)
      (Eq.subst (motive := Nat.le H.succ) h (Nat.le_add_right H.succ i))))
    (fun _ same => Nat.succ_ne_zero Nat.zero (Int.ofNat_inj.mp same).symm)

end Shift

/-! ### The bound is attained -/

/-- Two total actions that permute exactly `n` states, and whose shortest ambiguous record has
    length exactly `n(n-1)/2`. -/
private abbrev TwoActionGoal (n : Nat) : Prop :=
  Exists (fun State : Type => Exists (fun move : State → ArchiveRotorAction → State =>
    Exists (fun reading : State → ArchiveRotorAction → Nat =>
      Exists (fun cost : State → ArchiveRotorAction → Int =>
      Exists (fun starts : List State => Exists (fun states : List State =>
        And (∀ a, Exists (fun back : State → State =>
            ∀ x, And (Eq (back (move x a)) x) (Eq (move (back x) a) x)))
          (And (∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x)))
          (And (∀ i j x, Eq (archiveStartAt states i) (Option.some x) →
              Eq (archiveStartAt states j) (Option.some x) → Eq i j)
            (And (Eq states.length n)
            (And (allowedReplayAmbiguityWithin (archiveTotalStep move reading) cost Nat.beq
                (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
                (archiveStatePairBudget n))
              (Not (allowedReplayAmbiguityWithin (archiveTotalStep move reading) cost Nat.beq
                (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
                (archiveStatePairBudget n).pred))))))))))))

private theorem goalOfLaws {S : Type} {turn shift : S → S} {mark : S → Nat} {charge : S → Int}
    {l r : S} {Q P n : Nat} (laws : ArchiveRotorLaws turn shift mark charge l r Q P)
    (unshift : S → S) (after : ∀ x, Eq (unshift (shift x)) x)
    (before : ∀ x, Eq (shift (unshift x)) x) (states : List S)
    (complete : ∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x)))
    (once : ∀ i j x, Eq (archiveStartAt states i) (Option.some x) →
      Eq (archiveStartAt states j) (Option.some x) → Eq i j)
    (count : Eq states.length n)
    (budget : Eq (Q.succ.mul P.succ) (archiveStatePairBudget n)) : TwoActionGoal n :=
  let unturn := fun x => orbit turn x Q
  have unturn_turn (x : S) : Eq (unturn (turn x)) x :=
    (orbit_add turn x Nat.zero.succ Q).symm.trans
      ((congrArg (fun n : Nat => orbit turn x n) (Nat.add_comm Nat.zero.succ Q)).trans
        (laws.returns x))
  let shortest := archive_rotor_shortest laws
  Exists.intro S (Exists.intro (archiveRotorMove turn shift) (Exists.intro
    (archiveRotorReading mark) (Exists.intro (archiveRotorCost charge) (Exists.intro
      (List.cons (turn l) (List.cons (turn r) List.nil)) (Exists.intro states (And.intro
        (fun a => ArchiveRotorAction.casesOn (motive := fun a => Exists (fun back : S → S =>
            ∀ x, And (Eq (back (archiveRotorMove turn shift x a)) x)
              (Eq (archiveRotorMove turn shift (back x) a) x))) a
          (Exists.intro unturn (fun x => And.intro (unturn_turn x) (laws.returns x)))
          (Exists.intro (fun x => unshift (unturn x)) (fun x => And.intro
            ((congrArg unshift (unturn_turn (shift x))).trans (after x))
            ((congrArg turn (before (unturn x))).trans (laws.returns x)))))
        (And.intro complete (And.intro once (And.intro count
          (Eq.subst (motive := fun b : Nat => And
              (allowedReplayAmbiguityWithin _ _ _ _ b)
              (Not (allowedReplayAmbiguityWithin _ _ _ _ b.pred))) budget shortest))))))))))

/-- All states of the ring. -/
def archiveRingStates (H : Nat) : List (ArchiveRing H) :=
  (List.map ArchiveRing.lower (archiveLinePlaces H)).append
    (List.cons .centre (List.map ArchiveRing.upper (archiveLinePlaces H)))

private theorem ringStates_length (H : Nat) :
    Eq (archiveRingStates H).length (H.succ.add H.succ).succ :=
  List.length_append.trans (Eq.map₂ Nat.add
    ((List.length_map _).trans (archiveLinePlaces_length H))
    (congrArg Nat.succ ((List.length_map _).trans (archiveLinePlaces_length H))))

private theorem ringStates_mem (s : ArchiveRing H) : List.Mem s (archiveRingStates H) :=
  List.mem_append.mpr (ArchiveRing.casesOn (motive := fun s => Or
      (List.Mem s (List.map ArchiveRing.lower (archiveLinePlaces H)))
      (List.Mem s (List.cons .centre (List.map ArchiveRing.upper (archiveLinePlaces H))))) s
    (fun x => Or.inl (List.mem_map.mpr
      (Exists.intro x (And.intro (archiveLinePlaces_mem x) rfl))))
    (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
    (fun x => Or.inr (List.mem_cons.mpr (Or.inr (List.mem_map.mpr
      (Exists.intro x (And.intro (archiveLinePlaces_mem x) rfl)))))))

private theorem ringStates_nodup (H : Nat) : (archiveRingStates H).Nodup :=
  let kind := fun s : ArchiveRing H =>
    ArchiveRing.casesOn (motive := fun _ => Nat) s (fun _ => Nat.zero) Nat.zero.succ
      (fun _ => Nat.zero.succ.succ)
  List.nodup_append.mpr (And.intro
    (List.Pairwise.map ArchiveRing.lower (fun x _ differ same => differ
      (congrArg (fun s : ArchiveRing H => ArchiveRing.casesOn (motive := fun _ => ArchiveLine H) s
        (fun y => y) x (fun _ => x)) same)) (archiveLinePlaces_nodup H))
    (And.intro
      (List.nodup_cons.mpr (And.intro
        (fun again => (List.mem_map.mp again).elim fun _ hx => Nat.succ_ne_zero Nat.zero
          (congrArg Nat.pred (congrArg kind hx.right)))
        (List.Pairwise.map ArchiveRing.upper (fun x _ differ same => differ
          (congrArg (fun s : ArchiveRing H => ArchiveRing.casesOn
            (motive := fun _ => ArchiveLine H) s (fun _ => x) x (fun y => y)) same))
          (archiveLinePlaces_nodup H))))
      (fun _ hs _ ht same => (List.mem_map.mp hs).elim fun _ hx => (List.mem_cons.mp ht).elim
        (fun hc => Nat.succ_ne_zero Nat.zero
          (congrArg kind (hx.right.trans (same.trans hc))).symm)
        (fun hu => (List.mem_map.mp hu).elim fun _ hy => Nat.succ_ne_zero Nat.zero.succ
          (congrArg kind (hx.right.trans (same.trans hy.right.symm))).symm))))

private theorem moreStates_mem (s : Option (ArchiveRing H)) : List.Mem s
    ((List.map Option.some (archiveRingStates H)).append (List.cons Option.none List.nil)) :=
  List.mem_append.mpr (Option.casesOn (motive := fun s => Or
      (List.Mem s (List.map Option.some (archiveRingStates H)))
      (List.Mem s (List.cons Option.none List.nil))) s
    (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
    (fun x => Or.inl (List.mem_map.mpr
              (Exists.intro x (And.intro (ringStates_mem x) rfl)))))

private theorem moreStates_nodup (H : Nat) :
    ((List.map Option.some (archiveRingStates H)).append
      (List.cons Option.none List.nil)).Nodup :=
  List.nodup_append.mpr (And.intro
    (List.Pairwise.map Option.some (fun x _ differ same =>
      differ (congrArg (fun o => o.getD x) same)) (ringStates_nodup H))
    (And.intro (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil))
      (fun _ hs _ ht same => (List.mem_map.mp hs).elim fun x hx => (List.mem_cons.mp ht).elim
        (fun here => noReplayAtMissingStart x (hx.right.trans (same.trans here)).symm)
        (fun no => False.elim (List.not_mem_nil no)))))

private theorem halves {a b : Nat} (h : Eq (a.add a) (b.add b)) : Eq a b :=
  have below {a b : Nat} (h : Eq (a.add a) (b.add b)) : Nat.le a b :=
    (Omega.Arithmetic.le_or_lt a b).elim (fun le => le) (fun lt => False.elim
      (Nat.lt_irrefl _ (Eq.subst (motive := Nat.lt (b.add b)) h (Nat.add_lt_add lt lt))))
  Nat.le_antisymm (below h) (below h.symm)

private theorem oddBudget (h : Nat) :
    Eq ((h.add h).succ.mul h) (archiveStatePairBudget (h.add h).succ) :=
  halves ((Nat.mul_add (h.add h).succ h h).symm.trans
    (archiveStatePairBudget_twice (h.add h).succ).symm)

private theorem evenBudget (h : Nat) :
    Eq ((h.add h).succ.mul h.succ) (archiveStatePairBudget (h.add h).succ.succ) :=
  (Nat.add_comm _ _).trans (congrArg (h.add h).succ.add (oddBudget h))

private theorem pairGoal : TwoActionGoal Nat.zero.succ.succ :=
  let charge := fun x : Bool => Bool.casesOn (motive := fun _ => Int) x Int.zero Int.one
  goalOfLaws (turn := fun x : Bool => x) (shift := fun x => x) (mark := fun _ => Nat.zero)
    (charge := charge) (l := Bool.false) (r := Bool.true) (Q := Nat.zero) (P := Nat.zero)
    { returns := fun _ => rfl
      marked := fun _ _ => rfl
      alone := fun _ _ _ small _ => Or.inr (Nat.eq_zero_of_le_zero small)
      free := fun _ no => False.elim (Nat.not_succ_le_zero _ no)
      charged := fun same => Nat.succ_ne_zero Nat.zero (Int.ofNat_inj.mp same).symm }
    (fun x => x) (fun _ => rfl) (fun _ => rfl)
    (List.cons Bool.false (List.cons Bool.true List.nil))
    (fun x => Bool.casesOn (motive := fun x => Exists (fun i => Eq (archiveStartAt
      (List.cons Bool.false (List.cons Bool.true List.nil)) i) (Option.some x))) x
      (Exists.intro Nat.zero rfl) (Exists.intro Nat.zero.succ rfl))
    ((archiveStartAt_nodup_iff _).mp (List.nodup_cons.mpr (And.intro
      (fun again => (List.mem_cons.mp again).elim falseDoesNotEqualTrue List.not_mem_nil)
      (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil)))))
    rfl rfl

private theorem parity (m : Nat) : Exists (fun H : Nat =>
    Or (Eq (H.add H) m) (Eq (H.add H).succ m)) :=
  Nat.rec (motive := fun m => Exists (fun H : Nat =>
      Or (Eq (H.add H) m) (Eq (H.add H).succ m)))
    (Exists.intro Nat.zero (Or.inl rfl))
    (fun _ ih => ih.elim fun H h => h.elim
      (fun even => Exists.intro H (Or.inr (congrArg Nat.succ even)))
      (fun odd => Exists.intro H.succ (Or.inl (congrArg Nat.succ
        ((Nat.succ_add H H).trans odd))))) m

private theorem largeGoal (m : Nat) : TwoActionGoal m.succ.succ.succ :=
  (parity m).elim fun H h =>
  have odd : Eq (H.succ.add H.succ).succ (H.add H).succ.succ.succ :=
    congrArg (fun n : Nat => n.succ.succ) (Nat.succ_add H H)
  h.elim
    (fun even => Eq.subst (motive := TwoActionGoal)
      (odd.trans (congrArg (fun n : Nat => n.succ.succ.succ) even))
      (goalOfLaws (ringLaws H) ringUnshift unshift_shift shift_unshift (archiveRingStates H)
        (fun s => (archiveStartAt_mem_iff s _).mp (ringStates_mem s))
        ((archiveStartAt_nodup_iff _).mp (ringStates_nodup H))
        (ringStates_length H) (oddBudget H.succ)))
    (fun more => Eq.subst (motive := TwoActionGoal)
      ((congrArg Nat.succ odd).trans (congrArg (fun n : Nat => n.succ.succ.succ) more))
      (goalOfLaws (moreLaws H) unshiftMore unshift_shiftMore shift_unshiftMore
        ((List.map Option.some (archiveRingStates H)).append (List.cons Option.none List.nil))
        (fun s => (archiveStartAt_mem_iff s _).mp (moreStates_mem s))
        ((archiveStartAt_nodup_iff _).mp (moreStates_nodup H))
        (List.length_append.trans (congrArg Nat.succ
          ((List.length_map _).trans (ringStates_length H)))) (evenBudget H.succ)))

/-- For every `n ≥ 2` some system has exactly `n` states and two actions that are legal in every
    state and permute the states, and its shortest ambiguous record has length exactly `n(n-1)/2`.
    The reading of an action may depend on the state. -/
theorem two_total_actions_attain_pair_budget (n : Nat) (two : Nat.le Nat.zero.succ.succ n) :
    Exists (fun State : Type => Exists (fun move : State → ArchiveRotorAction → State =>
      Exists (fun reading : State → ArchiveRotorAction → Nat =>
        Exists (fun cost : State → ArchiveRotorAction → Int =>
      Exists (fun starts : List State => Exists (fun states : List State =>
        And (∀ a, Exists (fun back : State → State =>
            ∀ x, And (Eq (back (move x a)) x) (Eq (move (back x) a) x)))
          (And (∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x)))
          (And (∀ i j x, Eq (archiveStartAt states i) (Option.some x) →
              Eq (archiveStartAt states j) (Option.some x) → Eq i j)
            (And (Eq states.length n)
            (And (allowedReplayAmbiguityWithin (archiveTotalStep move reading) cost Nat.beq
                (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
                (archiveStatePairBudget n))
              (Not (allowedReplayAmbiguityWithin (archiveTotalStep move reading) cost Nat.beq
                (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
                (archiveStatePairBudget n).pred)))))))))))) :=
  Nat.casesOn (motive := fun n => Nat.le Nat.zero.succ.succ n → TwoActionGoal n) n
    (fun no => False.elim (Nat.not_succ_le_zero _ no))
    (fun n => Nat.casesOn (motive := fun n => Nat.le Nat.zero.succ.succ n.succ →
        TwoActionGoal n.succ) n
      (fun no => False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ no)))
      (fun n _ => Nat.casesOn (motive := fun n => TwoActionGoal n.succ.succ) n pairGoal
        largeGoal)) two

end Omega.Computability
