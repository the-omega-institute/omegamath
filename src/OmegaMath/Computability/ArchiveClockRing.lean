/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchiveClockLine
public import OmegaMath.Computability.ArchiveClockRotor

/-! Omega original.

A ring of `2H + 3` states: a lower line, one centre and an upper line that runs the other way. One
turn around the ring has odd length. This is why the lower and the upper place with the same index
carry equal marks again only after a full turn.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability
open Omega
open Omega.FiniteOrbit (orbit orbit_add)
universe u

/-! ### The ring -/

/-- The `2H + 3` states of the ring. -/
inductive ArchiveRing (H : Nat) where
  | lower (x : ArchiveLine H)
  | centre
  | upper (x : ArchiveLine H)

section Ring
variable {H : Nat}

/-- One step around the ring: up the lower line, through the centre, down the upper line and back
    to the start. -/
def archiveRingTurn (s : ArchiveRing H) : ArchiveRing H :=
  ArchiveRing.casesOn (motive := fun _ => ArchiveRing H) s
    (fun x => archiveRaise x .centre .lower) (.upper (archiveLineTop H))
    (fun x => archiveDrop x (.lower (archiveLineBottom H)) .upper)

/-- The mark of a state: its index on its line, and `H + 1` at the centre. -/
def archiveRingMark (s : ArchiveRing H) : Nat :=
  ArchiveRing.casesOn (motive := fun _ => Nat) s (fun x => x.below) H.succ (fun x => x.below)

/-- The number of turns from the lowest state of the lower line. -/
private def ringPlace (s : ArchiveRing H) : Nat :=
  ArchiveRing.casesOn (motive := fun _ => Nat) s (fun x => x.below) H.succ
    (fun x => H.succ.succ.add x.above)

/-- The largest number of turns. -/
private def ringLast (H : Nat) : Nat := H.succ.add H.succ

private theorem place_lowestUpper : Eq (H.succ.succ.add H) (ringLast H) := Nat.succ_add H.succ H

private theorem reachLower : ∀ (b a : Nat) (h : Eq (b.add a) H),
    Eq (orbit archiveRingTurn (.lower (archiveLineBottom H)) b)
      (ArchiveRing.lower ⟨b, a, h⟩) :=
  Nat.rec (motive := fun b => ∀ (a : Nat) (h : Eq (b.add a) H),
      Eq (orbit archiveRingTurn (.lower (archiveLineBottom H)) b)
        (ArchiveRing.lower ⟨b, a, h⟩))
    (fun _ _ => congrArg ArchiveRing.lower (ArchiveLine.ext rfl))
    (fun b ih a h => congrArg archiveRingTurn (ih a.succ ((Nat.succ_add b a).symm.trans h)))

private theorem reachUpper : ∀ (a b : Nat) (h : Eq (b.add a) H),
    Eq (orbit archiveRingTurn (.lower (archiveLineBottom H)) (H.succ.succ.add a))
      (ArchiveRing.upper ⟨b, a, h⟩) :=
  Nat.rec (motive := fun a => ∀ (b : Nat) (h : Eq (b.add a) H),
      Eq (orbit archiveRingTurn (.lower (archiveLineBottom H)) (H.succ.succ.add a))
        (ArchiveRing.upper ⟨b, a, h⟩))
    (fun b h => (congrArg (fun s => archiveRingTurn (archiveRingTurn s))
      (reachLower H Nat.zero rfl)).trans (congrArg ArchiveRing.upper (ArchiveLine.ext
        (x := archiveLineTop H) (y := ArchiveLine.mk b Nat.zero h) h.symm)))
    (fun a ih b h => congrArg archiveRingTurn (ih b.succ ((Nat.succ_add b a).trans h)))

/-- Every state is reached from the lowest one by as many turns as its place says. -/
private theorem reachPlace (s : ArchiveRing H) :
    Eq (orbit archiveRingTurn (.lower (archiveLineBottom H)) (ringPlace s)) s :=
  ArchiveRing.casesOn (motive := fun s =>
      Eq (orbit archiveRingTurn (.lower (archiveLineBottom H)) (ringPlace s)) s) s
    (fun x => reachLower x.below x.above x.total)
    (congrArg archiveRingTurn (reachLower H Nat.zero rfl))
    (fun x => reachUpper x.above x.below x.total)

/-- After `2H + 3` turns every state is back. -/
theorem archiveRing_returns (s : ArchiveRing H) :
    Eq (orbit archiveRingTurn s (H.succ.add H.succ).succ) s :=
  let low := ArchiveRing.lower (archiveLineBottom H)
  let q := (ringLast H).succ
  have lowReturns : Eq (orbit archiveRingTurn low q) low :=
    congrArg archiveRingTurn (Eq.subst (motive := fun n : Nat =>
        Eq (orbit archiveRingTurn low n) (ArchiveRing.upper (archiveLineBottom H)))
      place_lowestUpper (reachUpper H Nat.zero (Nat.zero_add H)))
  Eq.subst (motive := fun s => Eq (orbit archiveRingTurn s q) s) (reachPlace s)
    ((orbit_add archiveRingTurn low (ringPlace s) q).symm.trans
      ((congrArg (fun n : Nat => orbit archiveRingTurn low n)
        (Nat.add_comm (ringPlace s) q)).trans
        ((orbit_add archiveRingTurn low q (ringPlace s)).trans
          (congrArg (fun z => orbit archiveRingTurn z (ringPlace s)) lowReturns))))

private theorem turnPlace (s : ArchiveRing H) :
    Or (Eq (ringPlace (archiveRingTurn s)) (ringPlace s).succ)
      (And (Eq (ringPlace s) (ringLast H)) (Eq (ringPlace (archiveRingTurn s)) Nat.zero)) :=
  let P := fun s : ArchiveRing H => Or (Eq (ringPlace (archiveRingTurn s)) (ringPlace s).succ)
    (And (Eq (ringPlace s) (ringLast H)) (Eq (ringPlace (archiveRingTurn s)) Nat.zero))
  ArchiveRing.casesOn (motive := P) s
    (archiveLine_byRaise (P := fun x => P (.lower x)) (Or.inl rfl) (fun _ _ _ => Or.inl rfl))
    (Or.inl rfl)
    (archiveLine_byDrop (P := fun x => P (.upper x)) (Or.inr (And.intro place_lowestUpper rfl))
      (fun _ _ _ => Or.inl rfl))

/-- The place after `s` turns, counted with whole rounds. -/
private theorem turnsPlace (x : ArchiveRing H) (s : Nat) : Exists (fun e : Nat =>
    Eq ((ringPlace (orbit archiveRingTurn x s)).add ((ringLast H).succ.mul e))
      ((ringPlace x).add s)) :=
  Nat.rec (motive := fun s => Exists (fun e : Nat =>
      Eq ((ringPlace (orbit archiveRingTurn x s)).add ((ringLast H).succ.mul e))
        ((ringPlace x).add s)))
    (Exists.intro Nat.zero rfl)
    (fun s ih => ih.elim fun e he => (turnPlace (orbit archiveRingTurn x s)).elim
      (fun next => Exists.intro e ((congrArg (fun p : Nat => p.add ((ringLast H).succ.mul e))
        next).trans ((Nat.succ_add _ _).trans (congrArg Nat.succ he))))
      (fun round => Exists.intro e.succ ((congrArg (fun p : Nat =>
          p.add ((ringLast H).succ.mul e.succ)) round.right).trans ((Nat.zero_add _).trans
        (congrArg Nat.succ ((Nat.add_comm _ (ringLast H)).trans ((congrArg (fun p : Nat =>
          p.add ((ringLast H).succ.mul e)) round.left.symm).trans he))))))) s

private theorem indexNotCentre (x : ArchiveLine H) (h : Eq x.below H.succ) : False :=
  Nat.lt_irrefl H (Eq.subst (motive := fun n : Nat => Nat.le n H) h
    (Eq.subst (motive := Nat.le x.below) x.total (Nat.le_add_right x.below x.above)))

/-- Only the centre has the mark `H + 1`. -/
private theorem mark_centre (s : ArchiveRing H) (h : Eq (archiveRingMark s) H.succ) :
    Eq s .centre :=
  ArchiveRing.casesOn (motive := fun s => Eq (archiveRingMark s) H.succ → Eq s .centre) s
    (fun x h => False.elim (indexNotCentre x h)) (fun _ => rfl)
    (fun x h => False.elim (indexNotCentre x h)) h

private theorem crossPlaces {x y : ArchiveLine H} (h : Eq x.below y.below) :
    Eq (x.below.add (H.succ.succ.add y.above)) (ringLast H) :=
  (congrArg (fun b : Nat => b.add (H.succ.succ.add y.above)) h).trans
    ((Nat.add_left_comm y.below H.succ.succ y.above).trans
      ((congrArg H.succ.succ.add y.total).trans place_lowestUpper))

/-- States with equal marks coincide or lie opposite each other. -/
private theorem mark_places (s t : ArchiveRing H)
    (h : Eq (archiveRingMark s) (archiveRingMark t)) :
    Or (Eq s t) (Eq ((ringPlace s).add (ringPlace t)) (ringLast H)) :=
  ArchiveRing.casesOn (motive := fun t => Eq (archiveRingMark s) (archiveRingMark t) →
      Or (Eq s t) (Eq ((ringPlace s).add (ringPlace t)) (ringLast H))) t
    (fun y => ArchiveRing.casesOn (motive := fun s => Eq (archiveRingMark s) y.below →
        Or (Eq s (.lower y)) (Eq ((ringPlace s).add y.below) (ringLast H))) s
      (fun _ h => Or.inl (congrArg ArchiveRing.lower (ArchiveLine.ext h)))
      (fun h => False.elim (indexNotCentre y h.symm))
      (fun _ h => Or.inr ((Nat.add_comm _ _).trans (crossPlaces h.symm))))
    (fun h => Or.inl (mark_centre s h))
    (fun y => ArchiveRing.casesOn (motive := fun s => Eq (archiveRingMark s) y.below →
        Or (Eq s (.upper y)) (Eq ((ringPlace s).add (ringPlace (.upper y))) (ringLast H))) s
      (fun _ h => Or.inr (crossPlaces h))
      (fun h => False.elim (indexNotCentre y h.symm))
      (fun _ h => Or.inl (congrArg ArchiveRing.upper (ArchiveLine.ext h)))) h

private theorem oddNotEven : ∀ a b : Nat, Not (Eq (a.add a).succ (b.add b)) :=
  have double (b : Nat) : Eq (b.succ.add b.succ) (b.add b).succ.succ :=
    congrArg Nat.succ (Nat.succ_add b b)
  Nat.rec (motive := fun a => ∀ b : Nat, Not (Eq (a.add a).succ (b.add b)))
    (fun b => Nat.casesOn (motive := fun b => Not (Eq Nat.zero.succ (b.add b))) b
      (Nat.succ_ne_zero _)
      (fun b h => Nat.succ_ne_zero _ (congrArg Nat.pred (h.trans (double b))).symm))
    (fun a ih b => Nat.casesOn (motive := fun b => Not (Eq (a.succ.add a.succ).succ (b.add b))) b
      (Nat.succ_ne_zero _)
      (fun b h => ih b (congrArg (fun n : Nat => n.pred.pred)
        ((congrArg Nat.succ (double a)).symm.trans (h.trans (double b))))))

/-- Whole rounds of odd length that make twice at most one round are two rounds. -/
private theorem fullRound {h t e : Nat} (small : Nat.le t (h.add h))
    (rounds : Eq ((h.add h).succ.mul e) (t.succ.add t.succ)) : Eq t (h.add h) :=
  (Nat.eq_or_lt_of_le small).elim (fun full => full) (fun more =>
    let q := (h.add h).succ
    have short : Nat.lt (q.mul e) (q.mul Nat.zero.succ.succ) :=
      Eq.subst (motive := fun n : Nat => Nat.lt n _) rounds.symm
        (Eq.subst (motive := Nat.lt (t.succ.add t.succ))
          (congrArg (fun n : Nat => n.add q) (Nat.zero_add q).symm)
          (Nat.add_lt_add (Nat.succ_lt_succ more) (Nat.succ_lt_succ more)))
    have few : Nat.lt e Nat.zero.succ.succ :=
      (Omega.Arithmetic.le_or_lt Nat.zero.succ.succ e).elim
        (fun many => False.elim (Nat.not_le_of_lt short (Nat.mul_le_mul_left q many)))
        (fun few => few)
    (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ few)).elim
      (fun one => False.elim (oddNotEven h t.succ ((Nat.zero_add q).symm.trans
        ((congrArg q.mul one).symm.trans rounds))))
      (fun none => False.elim (Nat.succ_ne_zero _ ((congrArg q.mul
        (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ none))).symm.trans rounds).symm)))

/-- Opposite states, turned equally often but less than a full round, coincide or differ in their
    marks. -/
theorem archiveRing_alone (x y : ArchiveLine H) (same : Eq x.below y.below) (t : Nat)
    (small : Nat.le t (H.succ.add H.succ))
    (marks : Eq (archiveRingMark (orbit archiveRingTurn (.lower x) t.succ))
      (archiveRingMark (orbit archiveRingTurn (.upper y) t.succ))) :
    Or (Eq (orbit archiveRingTurn (.lower x) t.succ)
      (orbit archiveRingTurn (.upper y) t.succ)) (Eq t (H.succ.add H.succ)) :=
  (mark_places _ _ marks).elim Or.inl (fun opposite => Or.inr (
    (turnsPlace (.lower x) t.succ).elim fun e he => (turnsPlace (.upper y) t.succ).elim fun f hf =>
      let q := (ringLast H).succ
      have sum : Eq ((ringLast H).add (q.mul (e.add f))) ((ringLast H).add (t.succ.add t.succ)) :=
        (Eq.map₂ Nat.add opposite.symm (Nat.mul_add q e f)).trans
          ((Nat.add_add_add_comm _ _ _ _).trans ((Eq.map₂ Nat.add he hf).trans
            ((Nat.add_add_add_comm _ _ _ _).trans
              (congrArg (fun n : Nat => n.add (t.succ.add t.succ)) (crossPlaces same)))))
      fullRound small (Nat.add_left_cancel sum)))

/-- The centre has the mark `H + 1` again only after a full round. -/
theorem archiveRing_centre_alone (t : Nat) (small : Nat.le t (H.succ.add H.succ))
    (mark : Eq (archiveRingMark (orbit archiveRingTurn (ArchiveRing.centre (H := H)) t.succ))
      H.succ) :
    Eq t (H.succ.add H.succ) :=
  (turnsPlace (H := H) .centre t.succ).elim fun e he =>
    let q := (ringLast H).succ
    have rounds : Eq (q.mul e) t.succ := Nat.add_left_cancel (n := H.succ)
      ((congrArg (fun s : ArchiveRing H => (ringPlace s).add (q.mul e))
        (mark_centre _ mark)).symm.trans he)
    Nat.casesOn (motive := fun e => Eq (q.mul e) t.succ → Eq t (ringLast H)) e
      (fun no => False.elim (Nat.succ_ne_zero _ no.symm))
      (fun e h => Nat.le_antisymm small (Nat.le_of_succ_le_succ
        (Eq.subst (motive := Nat.le q) h (Nat.le_add_left q (q.mul e))))) rounds

end Ring

end Omega.Computability
