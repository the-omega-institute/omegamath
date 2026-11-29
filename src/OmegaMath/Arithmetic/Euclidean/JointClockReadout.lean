module
prelude
public import OmegaMath.Arithmetic.Euclidean.Division

/-! Omega original.

Two observed modular phases determine a third precisely when its period
divides every common multiple of the two observed periods.
-/

noncomputable section

namespace Omega.Arithmetic

open Omega

private theorem exists_add_eq_of_le {a b : Nat} (h : Nat.le a b) :
    Exists (fun k => Eq (a.add k) b) :=
  Nat.le.rec (motive := fun n _ => Exists (fun k => Eq (a.add k) n))
    (Exists.intro Nat.zero (Nat.add_zero a))
    (fun _ ih => ih.elim (fun k e =>
      Exists.intro k.succ ((Nat.add_succ a k).trans (congrArg Nat.succ e)))) h

private theorem dvd_of_multiple_gap {d q q' gap : Nat}
    (h : Eq ((d.mul q).add gap) (d.mul q')) : Dvd d gap :=
  (le_or_lt q q').elim
    (fun le => (exists_add_eq_of_le le).elim (fun k atQ' =>
      have rebuild : Eq (d.mul q') ((d.mul q).add (d.mul k)) :=
        (congrArg (Nat.mul d) atQ'.symm).trans (Nat.mul_add d q k)
      Exists.intro k (Nat.add_left_cancel (h.trans rebuild))))
    (fun lt =>
      have bound : Nat.le ((d.mul q).add gap) (d.mul q) :=
        Eq.subst (motive := fun a => Nat.le a (d.mul q)) h.symm
          (mul_le_mul_left (le_of_lt lt) d)
      have noGap : Eq ((d.mul q).add gap) (d.mul q) :=
        Nat.le_antisymm bound (Nat.le_add_right (d.mul q) gap)
      Eq.subst (motive := Dvd d)
        (Nat.add_left_cancel (noGap.trans (Nat.add_zero (d.mul q)).symm)).symm
        (dvd_zero d))

/-- Two ticks separated by a gap have equal phase precisely when the period divides the gap. -/
private theorem samePhaseAfter_iff_dvd (period tick gap : Nat)
    (positive : Nat.lt Nat.zero period) :
    Iff (Eq (divMod tick period).remainder (divMod (tick.add gap) period).remainder)
      (Dvd period gap) :=
  let initial := divMod tick period
  let shifted := divMod (tick.add gap) period
  have initialSpec := divMod_spec tick period positive
  have shiftedSpec := divMod_spec (tick.add gap) period positive
  have decompose : Eq (((period.mul initial.quotient).add gap).add initial.remainder)
      ((period.mul shifted.quotient).add shifted.remainder) :=
    (Nat.add_right_comm _ _ _).trans
      ((congrArg (fun n : Nat => n.add gap) initialSpec.left.symm).trans shiftedSpec.left)
  Iff.intro
    (fun equalRemainders =>
      dvd_of_multiple_gap (Nat.add_right_cancel
        (decompose.trans (congrArg (Nat.add _) equalRemainders.symm))))
    (fun h => h.elim (fun k factor =>
      have product := (Nat.mul_add period initial.quotient k).trans
        (congrArg (Nat.add (period.mul initial.quotient)) factor.symm)
      divMod_remainder_unique
        ((congrArg (fun n : Nat => n.add initial.remainder) product).trans decompose)
        initialSpec.right shiftedSpec.right))

private abbrev phase (p t : Nat) : Nat := (divMod t p).remainder
private theorem false_eq_true_elim {C : Prop} (h : Eq Bool.false Bool.true) : C :=
  False.elim (Eq.subst (motive := Bool.rec (motive := fun _ => Prop) True False) h True.intro)
private def matchesPhases (m n a b t : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) Bool.false (natEq (phase n t) b) (natEq (phase m t) a)
private theorem matchesPhases_spec (m n a b t : Nat) : Iff (Eq (matchesPhases m n a b t) Bool.true)
    (And (Eq (phase m t) a) (Eq (phase n t) b)) :=
  natEq_cases (phase m t) a
    (fun z => Iff (Eq (Bool.rec (motive := fun _ => Bool) Bool.false (natEq (phase n t) b) z) Bool.true) (And (Eq (phase m t) a) (Eq (phase n t) b)))
    (fun e => natEq_cases (phase n t) b (fun z => Iff (Eq z Bool.true) (And (Eq (phase m t) a) (Eq (phase n t) b)))
      (fun f => Iff.intro (fun _ => And.intro e f) (fun _ => rfl))
      (fun nf => Iff.intro (fun h => false_eq_true_elim h) (fun h => False.elim (nf h.right))))
    (fun ne => Iff.intro (fun h => false_eq_true_elim h) (fun h => False.elim (ne h.left)))
private def lastMatchingTick (ok : Nat → Bool) (B : Nat) : Nat :=
  Nat.rec Nat.zero (fun k old => Bool.rec (motive := fun _ => Nat) old k (ok k)) B
private theorem lastMatchingTick_spec (ok : Nat → Bool) (B : Nat) : ∀ r, Nat.lt r B → Eq (ok r) Bool.true →
    Eq (ok (lastMatchingTick ok B)) Bool.true :=
  Nat.rec (motive := fun B => ∀ r, Nat.lt r B → Eq (ok r) Bool.true →
    Eq (ok (lastMatchingTick ok B)) Bool.true)
    (fun r h _ => False.elim (Nat.not_succ_le_zero r h))
    (fun k ih r hr hit =>
      let testAt := fun z => Eq (ok k) z → Eq (ok (Bool.rec (motive := fun _ => Nat) (lastMatchingTick ok k) k z)) Bool.true
      Bool.rec (motive := testAt)
        (fun no => (le_or_lt k r).elim
          (fun ge => have hkr := Nat.le_antisymm ge (Nat.le_of_succ_le_succ hr)
                     false_eq_true_elim (no.symm.trans ((congrArg ok hkr).trans hit)))
          (fun lt => ih r lt hit))
        (fun yes => yes) (ok k) rfl) B
private theorem phase_reduce_of_dvd {p period : Nat} (hp : Nat.lt Nat.zero p) (positive : Nat.lt Nat.zero period)
    (divides : Dvd p period) (tick : Nat) : Eq (phase p (phase period tick)) (phase p tick) :=
  let parts := divMod tick period
  let gap := period.mul parts.quotient
  have split : Eq (parts.remainder.add gap) tick :=
    (Nat.add_comm _ _).trans (divMod_spec tick period positive).left.symm
  have dividesGap := dvd_trans divides (Exists.intro parts.quotient rfl)
  ((samePhaseAfter_iff_dvd p parts.remainder gap hp).mpr dividesGap).trans
    (congrArg (phase p) split)
private def decodePhasePair (m n d a b : Nat) : Nat := phase d (lastMatchingTick (matchesPhases m n a b) (m.mul n))
private theorem decodePhasePair_of_consistent (m n d : Nat) (hm : Nat.lt Nat.zero m) (hn : Nat.lt Nat.zero n)
    (consistent : ∀ x y, Eq (phase m x) (phase m y) → Eq (phase n x) (phase n y) → Eq (phase d x) (phase d y))
    (t : Nat) : Eq (decodePhasePair m n d (phase m t) (phase n t)) (phase d t) :=
  let P := m.mul n
  let ok := matchesPhases m n (phase m t) (phase n t)
  let r := phase P t
  have hP := mul_pos hm hn
  have obs := And.intro (phase_reduce_of_dvd hm hP (Exists.intro n rfl) t)
    (phase_reduce_of_dvd hn hP (Exists.intro m (Nat.mul_comm m n)) t)
  have hit := (matchesPhases_spec m n (phase m t) (phase n t) r).mpr obs
  have selected := (matchesPhases_spec m n (phase m t) (phase n t) (lastMatchingTick ok P)).mp
    (lastMatchingTick_spec ok P r (divMod_spec t P hP).right hit)
  consistent _ t selected.left selected.right
private abbrev DividesCommonMultiples (m n d : Nat) := ∀ h, Dvd m h → Dvd n h → Dvd d h
private theorem decodePhasePair_of_dividesCommonMultiples (m n d : Nat) (hm : Nat.lt Nat.zero m) (hn : Nat.lt Nat.zero n)
    (hd : Nat.lt Nat.zero d) (common : DividesCommonMultiples m n d) (t : Nat) :
    Eq (decodePhasePair m n d (phase m t) (phase n t)) (phase d t) :=
  have agree (x y : Nat) (order : Nat.le x y)
      (mx : Eq (phase m x) (phase m y)) (nx : Eq (phase n x) (phase n y)) : Eq (phase d x) (phase d y) :=
    (exists_add_eq_of_le order).elim (fun gap shift =>
      let mShift := congrArg (phase m) shift
      let nShift := congrArg (phase n) shift
      have md := (samePhaseAfter_iff_dvd m x gap hm).mp (mx.trans mShift.symm)
      have nd := (samePhaseAfter_iff_dvd n x gap hn).mp (nx.trans nShift.symm)
      ((samePhaseAfter_iff_dvd d x gap hd).mpr (common gap md nd)).trans (congrArg (phase d) shift))
  decodePhasePair_of_consistent m n d hm hn (fun x y hx hy =>
    (le_or_lt x y).elim
      (fun l => agree x y l hx hy)
      (fun l => (agree y x (le_of_lt l) hx.symm hy.symm).symm)) t
private theorem dividesCommonMultiples_of_decoder {m n d : Nat} (hm : Nat.lt Nat.zero m) (hn : Nat.lt Nat.zero n)
    (hd : Nat.lt Nat.zero d) (f : Nat → Nat → Nat)
    (h : ∀ t, Eq (f (phase m t) (phase n t)) (phase d t)) : DividesCommonMultiples m n d :=
  fun k km kn =>
    let em := (dvd_iff_remainder_zero k m hm).mp km
    let en := (dvd_iff_remainder_zero k n hn).mp kn
    (dvd_iff_remainder_zero k d hd).mpr ((h k).symm.trans
      ((congrArg (fun v => f v (phase n k)) em).trans ((congrArg (f Nat.zero) en).trans (h Nat.zero))))

/-- A third clock is determined by two observed phases precisely when its period
    divides each common multiple of the two observed periods. -/
public theorem pairPhaseDecoder_iff_commonMultiples {m n d : Nat}
    (hm : Nat.lt Nat.zero m) (hn : Nat.lt Nat.zero n) (hd : Nat.lt Nat.zero d) :
    Iff
      (Exists (fun f : Nat → Nat → Nat => ∀ t,
        Eq (f (divMod t m).remainder (divMod t n).remainder) (divMod t d).remainder))
      (∀ k, Dvd m k → Dvd n k → Dvd d k) :=
  Iff.intro
    (fun h => h.elim (fun f agrees => dividesCommonMultiples_of_decoder hm hn hd f agrees))
    (fun h => Exists.intro (decodePhasePair m n d) (decodePhasePair_of_dividesCommonMultiples m n d hm hn hd h))

end Omega.Arithmetic
