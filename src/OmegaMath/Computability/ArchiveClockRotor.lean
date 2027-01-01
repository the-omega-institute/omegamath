/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchiveClockAmbiguity
public import OmegaMath.Computability.FiniteOrbit
import all OmegaMath.Computability.ArchiveClockApproximation
import all OmegaMath.Computability.ArchiveClockSearch

/-! Omega original.

Two actions that are legal in every state. The first one turns the states with period `q` and shows
nothing. The second one shows a mark, so that two different states can only follow it together when
they carry the same mark. If each of `p` marked pairs is met once in `q` turns and the second
action leads from one marked pair to the turned next one, the shortest ambiguous record has length
exactly `pq`.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability
open Omega
open Omega.FiniteOrbit (orbit orbit_add)
universe u v w

/-- The two actions. -/
inductive ArchiveRotorAction where
  | turn
  | jump

/-- The transitions of a system whose actions are legal in every state. -/
def archiveTotalStep {S : Type u} {A : Type v} {B : Type w} (move : S → A → S)
    (reading : S → A → B) (x : S) (action : A) : Option (PProd S B) :=
  Option.some ⟨move x action, reading x action⟩

section Rotor
variable {S : Type u} (turn shift : S → S) (mark : S → Nat) (charge : S → Int)

/-- `turn` turns. `jump` shifts to the next marked pair and turns. -/
def archiveRotorMove (x : S) (action : ArchiveRotorAction) : S :=
  ArchiveRotorAction.casesOn (motive := fun _ => S) action (turn x) (turn (shift x))

/-- Only `jump` shows the mark of the state. -/
def archiveRotorReading (x : S) (action : ArchiveRotorAction) : Nat :=
  ArchiveRotorAction.casesOn (motive := fun _ => Nat) action Nat.zero (mark x)

/-- Only `jump` has a cost. -/
def archiveRotorCost (x : S) (action : ArchiveRotorAction) : Int :=
  ArchiveRotorAction.casesOn (motive := fun _ => Int) action Int.zero (charge x)

/-- The marked pairs are the shifts of `l` and `r` by `0, …, P`. The turn has period `Q + 1`. A pair
    obtained from a marked pair by at most `Q + 1` turns carries equal marks only after the full
    period, unless its two states coincide. The costs of `jump` differ at the last marked pair
    only. -/
structure ArchiveRotorLaws (l r : S) (Q P : Nat) : Prop where
  returns : ∀ x, Eq (orbit turn x Q.succ) x
  marked : ∀ j, Nat.le j P → Eq (mark (orbit shift l j)) (mark (orbit shift r j))
  alone : ∀ j, Nat.le j P → ∀ t, Nat.le t Q →
    Eq (mark (orbit turn (orbit shift l j) t.succ))
      (mark (orbit turn (orbit shift r j) t.succ)) →
    Or (Eq (orbit turn (orbit shift l j) t.succ)
      (orbit turn (orbit shift r j) t.succ)) (Eq t Q)
  free : ∀ j, Nat.lt j P →
    Eq (charge (orbit shift l j)) (charge (orbit shift r j))
  charged : Not (Eq (charge (orbit shift l P)) (charge (orbit shift r P)))

variable {turn shift mark charge}

/-- The pair reached from marked pair `j` by `t + 1` turns. -/
private def rotorPair (turn shift : S → S) (l r : S) (j t : Nat) (x y : S) : Prop :=
  And (Eq (orbit turn (orbit shift l j) t.succ) x)
    (Eq (orbit turn (orbit shift r j) t.succ) y)

private def rotorCovers (turn shift : S → S) (l r : S) (Q P D : Nat) (x y : S) : Prop :=
  Exists (fun j : Nat => Exists (fun t : Nat => And (Nat.le j P) (And (Nat.le t Q)
    (And (Nat.le ((Q.succ.mul j).add t) D) (rotorPair turn shift l r j t x y)))))

private def rotorCovered (turn shift : S → S) (l r : S) (Q P D : Nat) (x y : S) : Prop :=
  Or (Eq x y) (Or (rotorCovers turn shift l r Q P D x y) (rotorCovers turn shift l r Q P D y x))

private theorem rotorEdge {l r : S} {Q P D : Nat}
    (laws : ArchiveRotorLaws turn shift mark charge l r Q P)
    (early : Nat.lt D (Q.succ.mul P.succ).pred) {x y : S}
    (pair : rotorCovers turn shift l r Q P D x y) (action : ArchiveRotorAction)
    (same : Eq (archiveRotorReading mark x action) (archiveRotorReading mark y action)) :
    And (Eq (archiveRotorCost charge x action) (archiveRotorCost charge y action))
      (rotorCovered turn shift l r Q P D.succ (archiveRotorMove turn shift x action)
        (archiveRotorMove turn shift y action)) :=
  pair.elim fun j hj => hj.elim fun t h =>
  let left := h.right.right.right.left
  let right := h.right.right.right.right
  let deep := h.right.right.left
  -- after the full period the pair is the marked pair again
  have back (z : S) (full : Eq t Q) : Eq (orbit turn z t.succ) z :=
    (congrArg (fun t : Nat => orbit turn z t.succ) full).trans (laws.returns z)
  (ArchiveRotorAction.casesOn (motive := fun action =>
      Eq (archiveRotorReading mark x action) (archiveRotorReading mark y action) →
      And (Eq (archiveRotorCost charge x action) (archiveRotorCost charge y action))
        (rotorCovered turn shift l r Q P D.succ (archiveRotorMove turn shift x action)
          (archiveRotorMove turn shift y action))) action
    (fun _ => And.intro rfl (Or.inr (Or.inl (Exists.intro j
      ((Nat.eq_or_lt_of_le h.right.left).elim
        (fun full => Exists.intro Nat.zero (And.intro h.left (And.intro (Nat.zero_le Q)
          (And.intro (Nat.le_trans (Nat.add_le_add_left (Nat.zero_le t) _) (Nat.le.step deep))
            (And.intro
              (congrArg turn ((back _ full).symm.trans left))
              (congrArg turn ((back _ full).symm.trans right)))))))
        (fun more => Exists.intro t.succ (And.intro h.left (And.intro more
          (And.intro (Nat.succ_le_succ deep)
            (And.intro (congrArg turn left) (congrArg turn right))))))))) ))
    (fun same => (laws.alone j h.left t h.right.left
        ((congrArg mark left).trans (same.trans (congrArg mark right.symm)))).elim
      (fun equal =>
        have met : Eq x y := left.symm.trans (equal.trans right)
        And.intro (congrArg charge met) (Or.inl (congrArg (fun z => turn (shift z)) met)))
      (fun full =>
        have atLeft : Eq (orbit shift l j) x := (back _ full).symm.trans left
        have atRight : Eq (orbit shift r j) y := (back _ full).symm.trans right
        have next : Nat.le ((Q.succ.mul j).add Q).succ D.succ := Nat.succ_le_succ
          (Eq.subst (motive := fun t => Nat.le ((Q.succ.mul j).add t) D) full deep)
        (Nat.eq_or_lt_of_le h.left).elim
          (fun last => False.elim (Nat.not_le_of_lt early (Nat.pred_le_pred
            (Eq.subst (motive := fun j : Nat => Nat.le ((Q.succ.mul j).add Q).succ D.succ) last
              next))))
          (fun more => And.intro
            ((congrArg charge atLeft).symm.trans ((laws.free j more).trans
              (congrArg charge atRight)))
            (Or.inr (Or.inl (Exists.intro j.succ (Exists.intro Nat.zero (And.intro more
              (And.intro (Nat.zero_le Q) (And.intro next (And.intro
                (congrArg (fun z => turn (shift z)) atLeft)
                (congrArg (fun z => turn (shift z)) atRight)))))))))))) ) same

private abbrev rotorAmbiguity (turn shift : S → S) (mark : S → Nat) (charge : S → Int) (x y : S)
    (h : Nat) : Prop :=
  replayAmbiguityWithin (archiveTotalStep (archiveRotorMove turn shift) (archiveRotorReading mark))
    (archiveRotorCost charge) Nat.beq x y h

private theorem rotorWitness {l r : S} {Q P : Nat}
    (laws : ArchiveRotorLaws turn shift mark charge l r Q P) (i : Nat) :
    ∀ j : Nat, Eq (j.add i) P → ∀ s t : Nat, Eq (t.add s) Q → rotorAmbiguity turn shift mark charge
      (orbit turn (orbit shift l j) t.succ)
      (orbit turn (orbit shift r j) t.succ) ((Q.succ.mul i).add s).succ :=
  let At := fun (j t h : Nat) => rotorAmbiguity turn shift mark charge
    (orbit turn (orbit shift l j) t.succ)
    (orbit turn (orbit shift r j) t.succ) h
  -- the same pair before a full period of turns
  have turned (j b : Nat) (base : At j Q b.succ) (s : Nat) :
      ∀ t : Nat, Eq (t.add s) Q → At j t (b.add s).succ :=
    Nat.rec (motive := fun s => ∀ t : Nat, Eq (t.add s) Q → At j t (b.add s).succ)
      (fun _ full => Eq.subst (motive := fun t => At j t b.succ) full.symm base)
      (fun s ih t total => replayAmbiguityWithin_cons
        (entry := PProd.mk ArchiveRotorAction.turn Nat.zero) _ _ _
        (And.intro rfl rfl) (And.intro rfl rfl) rfl
        (ih t.succ ((Nat.succ_add t s).trans total))) s
  have atPair (j h : Nat) (found : rotorAmbiguity turn shift mark charge
      (orbit shift l j) (orbit shift r j) h) : At j Q h :=
    Eq.subst (motive := fun x => rotorAmbiguity turn shift mark charge x
        (orbit turn (orbit shift r j) Q.succ) h) (laws.returns _).symm
      (Eq.subst (motive := fun y => rotorAmbiguity turn shift mark charge
        (orbit shift l j) y h) (laws.returns _).symm found)
  have reads (j : Nat) (inside : Nat.le j P) : Eq (Nat.beq (mark (orbit shift l j))
      (mark (orbit shift r j))) Bool.true :=
    Eq.subst (motive := fun m => Eq (Nat.beq (mark (orbit shift l j)) m) Bool.true)
      (laws.marked j inside) (Nat.beq_refl _)
  Nat.rec (motive := fun i => ∀ j : Nat, Eq (j.add i) P → ∀ s t : Nat, Eq (t.add s) Q →
      At j t ((Q.succ.mul i).add s).succ)
    (fun j last => turned j Nat.zero (atPair j Nat.zero.succ
      (replayAmbiguityWithin_single
        (entry := PProd.mk ArchiveRotorAction.jump (mark (orbit shift r j))) _ _ _
        (And.intro rfl (reads j (Nat.le_of_eq last))) (And.intro rfl (Nat.beq_refl _))
        (Eq.subst (motive := fun j => Not (Eq (charge (orbit shift l j))
          (charge (orbit shift r j)))) last.symm laws.charged))))
    (fun i ih j total =>
      have next : Eq (j.succ.add i) P := (Nat.succ_add j i).trans total
      have more : Nat.lt j P := Nat.le.intro next
      turned j (Q.succ.mul i.succ) (atPair j _
        (replayAmbiguityWithin_cons
          (entry := PProd.mk ArchiveRotorAction.jump (mark (orbit shift r j))) _ _ _
          (And.intro rfl (reads j (Nat.le_of_lt more))) (And.intro rfl (Nat.beq_refl _))
          (laws.free j more) (ih j.succ next Q Nat.zero (Nat.zero_add Q))))) i

/-- Under the rotor laws with period `q = Q + 1` and `p = P + 1` marked pairs, the shortest record
    that replays with different costs from the turned first marked pair has length exactly `pq`. -/
theorem archive_rotor_shortest {l r : S} {Q P : Nat}
    (laws : ArchiveRotorLaws turn shift mark charge l r Q P) :
    And (allowedReplayAmbiguityWithin
        (archiveTotalStep (archiveRotorMove turn shift) (archiveRotorReading mark))
        (archiveRotorCost charge) Nat.beq
        (fun x => Exists (fun i => Eq (archiveStartAt
          (List.cons (turn l) (List.cons (turn r) List.nil)) i) (Option.some x)))
        (Q.succ.mul P.succ))
      (Not (allowedReplayAmbiguityWithin
        (archiveTotalStep (archiveRotorMove turn shift) (archiveRotorReading mark))
        (archiveRotorCost charge) Nat.beq
        (fun x => Exists (fun i => Eq (archiveStartAt
          (List.cons (turn l) (List.cons (turn r) List.nil)) i) (Option.some x)))
        (Q.succ.mul P.succ).pred)) :=
  have isStart {x : S} (h : Exists (fun i => Eq (archiveStartAt
      (List.cons (turn l) (List.cons (turn r) List.nil)) i) (Option.some x))) :
      Or (Eq (turn l) x) (Eq (turn r) x) :=
    h.elim fun i => Nat.casesOn (motive := fun i => Eq (archiveStartAt
        (List.cons (turn l) (List.cons (turn r) List.nil)) i) (Option.some x) →
        Or (Eq (turn l) x) (Eq (turn r) x)) i
      (fun h => Or.inl (congrArg (fun o : Option S => o.getD x) h))
      (fun i => Nat.casesOn (motive := fun i => Eq (archiveStartAt
          (List.cons (turn l) (List.cons (turn r) List.nil)) i.succ) (Option.some x) →
          Or (Eq (turn l) x) (Eq (turn r) x)) i
        (fun h => Or.inr (congrArg (fun o : Option S => o.getD x) h))
        (fun _ no => False.elim (noReplayAtMissingStart x no)))
  have first {x y : S} (hx : Eq (turn l) x) (hy : Eq (turn r) y) :
      rotorCovers turn shift l r Q P Nat.zero x y :=
    Exists.intro Nat.zero (Exists.intro Nat.zero (And.intro (Nat.zero_le P) (And.intro
      (Nat.zero_le Q) (And.intro (Nat.le_refl _) (And.intro hx hy)))))
  And.intro
    (Exists.intro (turn l) (Exists.intro (turn r) (And.intro (Exists.intro Nat.zero rfl)
      (And.intro (Exists.intro Nat.zero.succ rfl)
        (rotorWitness laws P Nat.zero (Nat.zero_add P) Q Nat.zero (Nat.zero_add Q))))))
    (noReplayAmbiguityWithin_of_depthCoverage _ _ Nat.beq
      (fun _ _ => Iff.intro Nat.eq_of_beq_eq_true
        (fun h => Eq.subst (motive := fun b => Eq (Nat.beq _ b) Bool.true) h (Nat.beq_refl _)))
      _ _ (rotorCovered turn shift l r Q P)
      (fun _ _ hx hy => (isStart hx).elim
        (fun lx => (isStart hy).elim (fun ly => Or.inl (lx.symm.trans ly))
          (fun ry => Or.inr (Or.inl (first lx ry))))
        (fun rx => (isStart hy).elim (fun ly => Or.inr (Or.inr (first ly rx)))
          (fun ry => Or.inl (rx.symm.trans ry))))
      (fun D x y action _ b early covered ha hb same =>
        let next := fun {z : S} {c : PProd S Nat} (h : Eq (archiveTotalStep
            (archiveRotorMove turn shift) (archiveRotorReading mark) z action) (Option.some c)) =>
          congrArg (fun o : Option (PProd S Nat) =>
            o.getD ⟨archiveRotorMove turn shift z action, archiveRotorReading mark z action⟩) h
        have marks : Eq (archiveRotorReading mark x action) (archiveRotorReading mark y action) :=
          (congrArg PProd.snd (next ha)).trans (same.trans (congrArg PProd.snd (next hb)).symm)
        have goal : And (Eq (archiveRotorCost charge x action) (archiveRotorCost charge y action))
            (rotorCovered turn shift l r Q P D.succ (archiveRotorMove turn shift x action)
              (archiveRotorMove turn shift y action)) :=
          covered.elim
            (fun met => And.intro (congrArg (fun z => archiveRotorCost charge z action) met)
              (Or.inl (congrArg (fun z => archiveRotorMove turn shift z action) met)))
            (fun pair => pair.elim (fun ahead => rotorEdge laws early ahead action marks)
              (fun behind =>
                let edge := rotorEdge laws early behind action marks.symm
                And.intro edge.left.symm (edge.right.elim (fun met => Or.inl met.symm)
                  (fun pair => Or.inr (pair.elim Or.inr Or.inl)))))
        And.intro goal.left (Eq.subst (motive := fun z => rotorCovered turn shift l r Q P D.succ
            z b.fst) (congrArg PProd.fst (next ha))
          (Eq.subst (motive := rotorCovered turn shift l r Q P D.succ
            (archiveRotorMove turn shift x action)) (congrArg PProd.fst (next hb)) goal.right))))

end Rotor

end Omega.Computability
