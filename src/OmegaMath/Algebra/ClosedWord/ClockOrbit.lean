/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.Bool
public import OmegaMath.Algebra.ClosedWord.ClockCount
public import OmegaMath.Algebra.ClosedWord.Code

/-!
Omega original.

Orbit representatives and free coordinates. The least code in each orbit selects
one point, without a choice principle. The two other points of each triple give
independent coordinates for functions with zero orbit sum.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord.Word

open FiniteCount

/-- Compare a point with both neighbours on the orbit. -/
def firstOnOrbit (P : Word) (x : Point) : Bool :=
  (Nat.ble x.code (P.act x).code).and (Nat.ble x.code (P.inv.act x).code)

/-- The point of least code on its orbit. -/
def Representative (P : Word) (x : Point) : Prop := Eq (P.firstOnOrbit x) .true

/-- The representative of a nontrivial orbit. -/
def CycleStart (P : Word) (x : Point) : Prop :=
  And (P.Representative x) (Not (Eq x P.clockCenter))

variable {P : Word} {x : Point}

private theorem least (P : Word) (x : Point) : Iff (P.Representative x)
    (And (Nat.le x.code (P.act x).code) (Nat.le x.code (P.inv.act x).code)) :=
  Iff.intro (fun h =>
    have e := Bool.and_eq_true_iff.mp h
    ⟨Nat.le_of_ble_eq_true e.left, Nat.le_of_ble_eq_true e.right⟩)
    (fun h => Bool.and_eq_true_iff.mpr
      ⟨Nat.ble_eq_true_of_le h.left, Nat.ble_eq_true_of_le h.right⟩)

private theorem back_center (h : P.IsClock) : Eq (P.inv.act P.clockCenter) P.clockCenter :=
  (congrArg P.inv.act (act_clockCenter h)).symm.trans (act_inv h.reversible _)

/-- The unique fixed point represents its orbit. -/
theorem representative_center (h : P.IsClock) : P.Representative P.clockCenter :=
  (least _ _).mpr ⟨Nat.le_of_eq (congrArg Point.code (act_clockCenter h).symm),
    Nat.le_of_eq (congrArg Point.code (back_center h).symm)⟩

/-- One of the three visits is the representative. -/
theorem representative_cases (h : P.IsClock) (x : Point) :
    Or (P.Representative x) (Or (P.Representative (P.act x)) (P.Representative (P.inv.act x))) :=
  let a := x.code
  let b := (P.act x).code
  let c := (P.inv.act x).code
  have next (bc : Nat.le b c) (ba : Nat.le b a) : P.Representative (P.act x) :=
    (least _ _).mpr ⟨Eq.subst (motive := fun t => Nat.le b (Point.code t)) (act_sq h x).symm bc,
      Eq.subst (motive := fun t => Nat.le b (Point.code t)) (act_inv h.reversible x).symm ba⟩
  have prev (ca : Nat.le c a) (cb : Nat.le c b) : P.Representative (P.inv.act x) :=
    (least _ _).mpr ⟨Eq.subst (motive := fun t => Nat.le c (Point.code t)) (inv_act h.reversible x).symm ca,
      Eq.subst (motive := fun t => Nat.le c (Point.code t)) (inv_act_sq h x).symm cb⟩
  (Nat.le_total a b).elim
    (fun ab => (Nat.le_total a c).elim (fun ac => Or.inl ((least _ _).mpr ⟨ab, ac⟩))
      (fun ca => Or.inr (Or.inr (prev ca (Nat.le_trans ca ab)))))
    (fun ba => Or.inr ((Nat.le_total b c).elim (fun bc => Or.inl (next bc ba))
      (fun cb => Or.inr (prev (Nat.le_trans cb ba) cb))))

/-- Both neighbours of the start of a triple have larger codes. -/
theorem CycleStart.neighbours (s : P.CycleStart x) (h : P.IsClock) :
    And (Not (P.Representative (P.act x))) (Not (P.Representative (P.inv.act x))) :=
  have low := (least _ _).mp s.left
  have ne := three_cycle h s.right
  ⟨fun e => ne.left ((Point.code_eq_iff _ _).mp (Nat.le_antisymm
    (Eq.subst (motive := fun t => Nat.le (P.act x).code (Point.code t))
      (act_inv h.reversible x) ((least _ _).mp e).right) low.left)),
   fun e => ne.right.left ((act_sq h x).trans ((Point.code_eq_iff _ _).mp (Nat.le_antisymm
    (Eq.subst (motive := fun t => Nat.le (P.inv.act x).code (Point.code t))
      (inv_act h.reversible x) ((least _ _).mp e).left) low.right)))⟩

/-- Prove a property on all points by treating the centre and each oriented triple. -/
theorem orbit_induction (h : P.IsClock) {S : Point → Prop} (center : S P.clockCenter)
    (triple : ∀ r, P.CycleStart r → And (S r) (And (S (P.act r)) (S (P.inv.act r)))) :
    ∀ x, S x :=
  have visit (r : Point) (hr : P.Representative r) :
      And (S r) (And (S (P.act r)) (S (P.inv.act r))) :=
    (HasCount.rel_or_not eqEquivalence Point.hasCard (a := r) (b := P.clockCenter)
      True.intro True.intro).elim
      (fun e => Eq.subst (motive := fun x => And (S x) (And (S (P.act x)) (S (P.inv.act x))))
        e.symm ⟨center, Eq.subst (motive := S) (act_clockCenter h).symm center,
          Eq.subst (motive := S) (back_center h).symm center⟩)
      (fun ne => triple r ⟨hr, ne⟩)
  fun x => (representative_cases h x).elim (fun a => (visit x a).left)
    (Or.rec (fun b => Eq.subst (motive := S) (act_inv h.reversible x) (visit _ b).right.right)
      (fun c => Eq.subst (motive := S) (inv_act h.reversible x) (visit _ c).right.left))

private theorem count_neighbours (h : P.IsClock) {n : Nat} (hn : HasCount Eq P.CycleStart n) :
    HasCount Eq (fun x => Not (P.Representative x)) (Nat.add n n) :=
  have forward : HasCount Eq (fun x => P.CycleStart (P.inv.act x)) n :=
    HasCount.image eqEquivalence hn P.act
      (fun r s => Eq.subst (motive := P.CycleStart) (act_inv h.reversible r).symm s)
      (fun _ _ _ _ => congrArg P.act)
      (fun r t _ _ e => (act_inv h.reversible r).symm.trans
        ((congrArg P.inv.act e).trans (act_inv h.reversible t)))
      (fun x a => ⟨P.inv.act x, a, (inv_act h.reversible x).symm⟩)
  have backward : HasCount Eq (fun x => P.CycleStart (P.act x)) n :=
    HasCount.image eqEquivalence hn P.inv.act
      (fun r s => Eq.subst (motive := P.CycleStart) (inv_act h.reversible r).symm s)
      (fun _ _ _ _ => congrArg P.inv.act)
      (fun r t _ _ e => (inv_act h.reversible r).symm.trans
        ((congrArg P.act e).trans (inv_act h.reversible t)))
      (fun x a => ⟨P.act x, a, (act_inv h.reversible x).symm⟩)
  (forward.union backward (fun x _ a b e => (a.neighbours h).right
    (Eq.subst (motive := P.Representative)
      ((inv_act_sq h x).trans (congrArg P.act e)).symm b.left))).congr
    (orbit_induction h
      (Iff.intro (Or.rec (fun e => False.elim (e.right (back_center h)))
        (fun e => False.elim (e.right (act_clockCenter h))))
        (fun e => False.elim (e (representative_center h))))
      (fun r a =>
        have ne := a.neighbours h
        ⟨⟨Or.rec (fun e => False.elim (ne.right e.left)) (fun e => False.elim (ne.left e.left)),
          fun e => False.elim (e a.left)⟩,
          ⟨fun _ => ne.left, fun _ => Or.inl
            (Eq.subst (motive := P.CycleStart) (act_inv h.reversible r).symm a)⟩,
          ⟨fun _ => ne.right, fun _ => Or.inr
            (Eq.subst (motive := P.CycleStart) (inv_act h.reversible r).symm a)⟩⟩))

/-- Exactly one point is fixed. -/
theorem hasCount_fixed (h : P.IsClock) :
    HasCount Eq (fun x => Eq (P.act x) x) 1 :=
  hasCount_one P.clockCenter (act_clockCenter h) (fun _ => eq_clockCenter_of_act_eq h)

private theorem count_reps (h : P.IsClock) {n : Nat} (hn : HasCount Eq P.CycleStart n) :
    HasCount Eq P.Representative (Nat.add 1 n) :=
  have single : HasCount Eq (fun x => Eq x P.clockCenter) 1 :=
    hasCount_one P.clockCenter rfl (fun _ e => e)
  (single.union hn (fun _ _ a b e => b.right (e.symm.trans a))).congr (fun x =>
    Iff.intro (Or.rec (fun e => Eq.subst (motive := P.Representative) e.symm
      (representative_center h)) And.left)
      (fun a => (HasCount.rel_or_not eqEquivalence Point.hasCard (a := x)
        (b := P.clockCenter) True.intro True.intro).elim Or.inl (fun ne => Or.inr ⟨a, ne⟩)))

/-- Exactly 21 distinct three-cycles, counted once each at their least code. -/
theorem hasCount_threeCycles (h : P.IsClock) : HasCount Eq P.CycleStart 21 :=
  have decide (x : Point) : Or (P.CycleStart x) (Not (P.CycleStart x)) :=
    (Bool.eq_false_or_eq_true (P.firstOnOrbit x)).elim
      (fun e => (HasCount.rel_or_not eqEquivalence Point.hasCard (a := x)
        (b := P.clockCenter) True.intro True.intro).elim
        (fun q => Or.inr (fun a => a.right q)) (fun ne => Or.inl ⟨e, ne⟩))
      (fun e => Or.inr (fun a => Bool.ne_false_of_eq_true a.left e))
  let ⟨n, _, hn⟩ := HasCard.count eqEquivalence Point.hasCard
    (fun _ _ e => Eq.subst (motive := P.CycleStart) e) decide
  have total := HasCard.count_add_count_not eqEquivalence Point.hasCard
    (fun _ _ e => Eq.subst (motive := P.Representative) e)
    (count_reps h hn) (count_neighbours h hn)
  have size : Eq (Nat.add n (Nat.add n n)) 63 :=
    Nat.add_left_cancel (n := 1) ((Nat.add_assoc 1 n (Nat.add n n)).symm.trans total)
  have scale : Eq (Nat.mul n 3) 63 :=
    (congrArg (fun t => Nat.add (Nat.add t n) n) (Nat.zero_add n)).trans
      ((Nat.add_assoc n n n).trans size)
  have val : Eq n 21 := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 2)
    ((Nat.mul_comm 3 n).trans scale)
  Eq.subst (motive := HasCount Eq P.CycleStart) val hn

/-- One free invariant coordinate for each of 22 orbits. -/
theorem hasCount_representatives (h : P.IsClock) : HasCount Eq P.Representative 22 :=
  count_reps h (hasCount_threeCycles h)

/-- Two free difference coordinates for each of 21 triples. -/
theorem hasCount_nonrepresentatives (h : P.IsClock) :
    HasCount Eq (fun x => Not (P.Representative x)) 42 :=
  count_neighbours h (hasCount_threeCycles h)

end Omega.ClosedWord.Word
