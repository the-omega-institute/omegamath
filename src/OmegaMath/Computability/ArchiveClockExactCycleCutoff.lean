/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockOneActionPeriod
import all OmegaMath.Computability.ArchiveClockOneActionPeriod
import Init.Data.Nat.Gcd
import Init.Data.Nat.Lemmas
import Init.Omega

/-! Omega original.

For exact recovery with one action and a constant reading, equal mean
charges make normalized cumulative costs periodic. Fine–Wilf gives the
required prefix length. A matching two-cycle clock has nonnegative charges.
-/

public section
namespace Omega.Computability.ArchiveTables

private def PeriodicWithin (f : Nat → A) (length period : Nat) : Prop :=
  ∀ k, k+period < length → f (k+period) = f k

private theorem periodicWithin_eq_mod (f : Nat → A) (length period : Nat)
    (positive : 0 < period) (periodic : PeriodicWithin f length period) (k : Nat) (inside : k < length) :
    f k = f (k%period) := by
  by_cases early : k < period
  · rw [Nat.mod_eq_of_lt early]
  · have previous : k-period < k := by omega
    have smaller := periodicWithin_eq_mod f length period positive periodic (k-period) (by omega)
    have parts : k-period+period = k := by omega
    have repeatEq := periodic (k-period) (parts.symm ▸ inside)
    rw [parts] at repeatEq
    exact repeatEq.trans (smaller.trans (congrArg f (Nat.mod_eq_sub_mod (by omega)).symm))
termination_by k

private theorem periodicWithin_gcd (f : Nat → A) (length p q : Nat)
    (left : 0 < p) (right : 0 < q)
    (enough : p+q-Nat.gcd p q ≤ length)
    (pPeriod : PeriodicWithin f length p) (qPeriod : PeriodicWithin f length q) :
    PeriodicWithin f length (Nat.gcd p q) := by
  by_cases order : p < q
  · rw [Nat.gcd_comm]
    exact periodicWithin_gcd f length q p right left (by simpa only [Nat.add_comm q p, Nat.gcd_comm q p] using enough)
      qPeriod pPeriod
  by_cases equal : p = q
  · subst q
    simpa only [Nat.gcd_self] using pPeriod
  have qlt : q < p := by omega
  let g := Nat.gcd p q
  have gPos : 0 < g := Nat.gcd_pos_of_pos_left _ left
  have divideQ : g ∣ q := Nat.gcd_dvd_right _ _
  have qMod : q%g = 0 := Nat.dvd_iff_mod_eq_zero.mp divideQ
  have gLeDiff : g ≤ p-q :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.gcd_dvd_left p q) divideQ)
  have lengthBig : 2*q ≤ length := by omega
  let suffix (i : Nat) := f (i+q)
  have suffixQ : PeriodicWithin suffix (length-q) q := by
    intro i within
    change f ((i+q)+q) = f (i+q)
    exact qPeriod (i+q) (by omega)
  have suffixDiff : PeriodicWithin suffix (length-q) (p-q) := by
    intro i within
    have sum : i+(p-q)+q = i+p := by omega
    change f (i+(p-q)+q) = f (i+q)
    rw [sum, pPeriod i (by omega), qPeriod i (by omega)]
  have sameGcd : Nat.gcd (p-q) q = g := Nat.gcd_sub_self_left (by omega)
  have reduced : PeriodicWithin suffix (length-q) g := by
    rw [← sameGcd]
    apply periodicWithin_gcd suffix (length-q) (p-q) q (by omega) right _ suffixDiff suffixQ
    rw [sameGcd]
    omega
  have atRepresentative (i : Nat) (inside : i < length) : f i = f (i%g+q) := by
    by_cases inSuffix : q ≤ i
    · have modShift : (i-q)%g = i%g := by
        calc
          (i-q)%g = ((i-q)+q)%g := by simp only [Nat.add_mod, qMod, Nat.add_zero, Nat.mod_mod]
          _ = i%g := congrArg (·%g) (by omega)
      have result := periodicWithin_eq_mod suffix (length-q) g gPos reduced (i-q) (by omega)
      change f ((i-q)+q) = f ((i-q)%g+q) at result
      rw [show i-q+q = i by omega, modShift] at result
      exact result
    · have result := periodicWithin_eq_mod suffix (length-q) g gPos reduced i (by omega)
      change f (i+q) = f (i%g+q) at result
      exact (qPeriod i (by omega)).symm.trans result
  change PeriodicWithin f length g
  intro i within
  rw [atRepresentative (i+g) within, atRepresentative i (by omega), Nat.add_mod_right]
termination_by (p+q, q)
decreasing_by
  · rw [Nat.add_comm q p]
    exact Prod.Lex.right _ order
  · apply Prod.Lex.left
    omega

private theorem periodicSequences_agree_of_prefix (f g : Nat → A) (p q : Nat)
    (pPos : 0 < p) (qPos : 0 < q)
    (periodF : ∀ k, f (k+p) = f k) (periodG : ∀ k, g (k+q) = g k)
    (agree : ∀ k, k < p+q-Nat.gcd p q → f k = g k) :
    ∀ k, f k = g k := by
  let length := p+q-Nat.gcd p q
  let d := Nat.gcd p q
  have depthP : p ≤ length := by have := Nat.gcd_le_right p qPos; omega
  have depthQ : q ≤ length := by have := Nat.gcd_le_left q pPos; omega
  have dPos : 0 < d := Nat.gcd_pos_of_pos_left _ pPos
  have pPeriod : PeriodicWithin f length p := fun k _ => periodF k
  have qPeriod : PeriodicWithin f length q := by
    intro k within
    rw [agree (k+q) within, agree k (by omega), periodG]
  have common : PeriodicWithin f length d := periodicWithin_gcd f length p q pPos qPos (Nat.le_refl _)
    pPeriod qPeriod
  intro k
  have left := periodicWithin_eq_mod f (k+1) p pPos (fun i _ => periodF i) k (by omega)
  have right := periodicWithin_eq_mod g (k+1) q qPos (fun i _ => periodG i) k (by omega)
  have inP := Nat.lt_of_lt_of_le (Nat.mod_lt k pPos) depthP
  have inQ := Nat.lt_of_lt_of_le (Nat.mod_lt k qPos) depthQ
  rw [left, right, ← agree (k%q) inQ,
    periodicWithin_eq_mod f length d dPos common (k%p) inP,
    periodicWithin_eq_mod f length d dPos common (k%q) inQ,
    Nat.mod_mod_of_dvd k (Nat.gcd_dvd_left p q), Nat.mod_mod_of_dvd k (Nat.gcd_dvd_right p q)]

universe u
variable {S : Type u}

private theorem archivePrefix_period_charge (step : S → S) (charge : S → Int)
    (start : S) (tail period k : Nat)
    (returns : clockOrbit step start (tail+period) = clockOrbit step start tail) :
    clockPrefixCharge step charge start (tail+(k+period)) -
      clockPrefixCharge step charge start (tail+k) =
    clockPrefixCharge step charge start (tail+period) -
      clockPrefixCharge step charge start tail := by
  induction k with
  | zero => simp only [Nat.zero_add, Nat.add_zero]
  | succ k ih =>
    have first : tail+(k+1+period) = tail+(k+period)+1 := by omega
    rw [first]
    change clockPrefixCharge step charge start (tail+(k+period)) +
        charge (clockOrbit step start (tail+(k+period))) -
      (clockPrefixCharge step charge start (tail+k) + charge (clockOrbit step start (tail+k))) =
      clockPrefixCharge step charge start (tail+period) - clockPrefixCharge step charge start tail
    have orbit := clockOrbit_period_at step start tail period returns k
    rw [Nat.add_assoc] at orbit
    rw [orbit]
    omega

/-- If the two trajectories return after their respective periods at the given
tail and have equal mean cycle charge, agreement through the tail and the
Fine–Wilf prefix forces agreement at every length. -/
theorem archiveClock_equalMean_agree_of_prefix (step : S → S) (charge : S → Int)
    (left right : S) (tail p q : Nat) (pPos : 0 < p) (qPos : 0 < q)
    (lReturn : clockOrbit step left (tail+p) = clockOrbit step left tail)
    (rReturn : clockOrbit step right (tail+q) = clockOrbit step right tail)
    (equalMean : (↑q : Int) * (clockPrefixCharge step charge left (tail+p) -
        clockPrefixCharge step charge left tail) =
      (↑p : Int) * (clockPrefixCharge step charge right (tail+q) -
        clockPrefixCharge step charge right tail))
    (tested : ∀ k, k < tail+(p+q-Nat.gcd p q) →
      clockPrefixCharge step charge left k = clockPrefixCharge step charge right k) :
    ∀ k, clockPrefixCharge step charge left k = clockPrefixCharge step charge right k := by
  let l := clockPrefixCharge step charge left
  let r := clockPrefixCharge step charge right
  let base := r (tail+q) - r tail
  let f (k : Nat) := (↑q : Int)*l (tail+k) - (↑k : Int)*base
  let g (k : Nat) := (↑q : Int)*r (tail+k) - (↑k : Int)*base
  change (↑q : Int)*(l (tail+p)-l tail) = (↑p : Int)*base at equalMean
  have fPeriod (k : Nat) : f (k+p) = f k := by
    dsimp only [f]
    have cost := archivePrefix_period_charge step charge left tail p k lReturn
    change l (tail+(k+p)) - l (tail+k) = l (tail+p) - l tail at cost
    have increment := congrArg (fun z : Int => (↑q : Int)*z) cost
    rw [Int.mul_sub, equalMean] at increment
    change (↑q : Int)*l (tail+(k+p)) - (↑q : Int)*l (tail+k) = (↑p : Int)*base at increment
    rw [← Int.ofNat_add_ofNat, Int.add_mul]
    omega
  have gPeriod (k : Nat) : g (k+q) = g k := by
    dsimp only [g]
    have cost := archivePrefix_period_charge step charge right tail q k rReturn
    change r (tail+(k+q)) - r (tail+k) = base at cost
    have increment := congrArg (fun z : Int => (↑q : Int)*z) cost
    rw [Int.mul_sub] at increment
    rw [← Int.ofNat_add_ofNat, Int.add_mul]
    omega
  have window (k : Nat) (within : k < p+q-Nat.gcd p q) : f k = g k := by
    dsimp only [f, g, l, r]
    rw [tested _ (by omega)]
  have same := periodicSequences_agree_of_prefix f g p q pPos qPos fPeriod gPeriod window
  intro k
  by_cases before : k < tail+(p+q-Nat.gcd p q)
  · exact tested k before
  · have time : tail+(k-tail) = k := by omega
    have equal := same (k-tail)
    dsimp only [f, g] at equal
    rw [time] at equal
    have scaled : (↑q : Int)*l k = (↑q : Int)*r k := by omega
    have nonzero : (↑q : Int) ≠ 0 := by omega
    exact Int.eq_of_mul_eq_mul_left nonzero scaled

private theorem periodicSequences_first_disagree (p q : Nat)
    (pPos : 0 < p) (qPos : 0 < q) :
    let cut := p+q-Nat.gcd p q-1
    ∃ f g : Nat → Bool, (∀ k, f (k+p) = f k) ∧ (∀ k, g (k+q) = g k) ∧
      (∀ k, k < cut → f k = g k) ∧ f cut ≠ g cut := by
  let cut := p+q-Nat.gcd p q-1
  change ∃ f g : Nat → Bool, _ ∧ _ ∧ (∀ k, k < cut → f k = g k) ∧ f cut ≠ g cut
  by_cases order : p < q
  · obtain ⟨f, g, pf, pg, agree, differ⟩ := periodicSequences_first_disagree q p qPos pPos
    rw [Nat.add_comm q p, Nat.gcd_comm q p] at agree differ
    exact ⟨g, f, pg, pf, fun k small => (agree k small).symm, Ne.symm differ⟩
  by_cases divides : Nat.gcd p q = q
  · have endAt : cut = p-1 := by dsimp only [cut]; omega
    refine ⟨fun k => k%p == p-1, fun _ => false, ?_, fun _ => rfl, ?_, ?_⟩
    · intro k
      simp only [Nat.add_mod_right]
    · intro k inside
      have early : k < p := by omega
      have different : k ≠ p-1 := by omega
      simpa only [Nat.mod_eq_of_lt early, beq_eq_false_iff_ne] using different
    · simp only [endAt, Nat.mod_eq_of_lt (by omega : p-1 < p), beq_self_eq_true]
      decide
  have order' : q < p := by
    by_cases same : p = q
    · subst p
      exact (divides (Nat.gcd_self _)).elim
    · omega
  let g := Nat.gcd p q
  have gPos : 0 < g := Nat.gcd_pos_of_pos_right _ qPos
  have gSmall : g < q := Nat.lt_of_le_of_ne (Nat.gcd_le_right _ qPos) divides
  have cutEq : cut = p+q-g-1 := rfl
  let smaller := (p-q)+q-Nat.gcd (p-q) q-1
  have difference : smaller = cut-q := by
    dsimp only [smaller, cut]
    rw [Nat.gcd_sub_self_left (by omega)]
    omega
  obtain ⟨a, b, aPeriod, bPeriod, agree, differ⟩ :=
    periodicSequences_first_disagree (p-q) q (by omega) qPos
  change (∀ k, k < smaller → a k = b k) at agree
  change a smaller ≠ b smaller at differ
  let f (k : Nat) := if k%p < q then b (k%p) else a (k%p-q)
  have fPeriod (k : Nat) : f (k+p) = f k := by simp only [f, Nat.add_mod_right]
  have base (k : Nat) (inRange : p ≤ k) (before : k ≤ cut) :
      f k = a (k-q) := by
    have remainder : k-p < q := by omega
    have reduced : k%p = k-p := by
      rw [Nat.mod_eq_sub_mod inRange, Nat.mod_eq_of_lt (by omega)]
    have earlier : k-p < smaller := by omega
    rw [show f k = b (k-p) by simp only [f, reduced, remainder, ite_true], ← agree _ earlier]
    have sum : k-q = (k-p)+(p-q) := by omega
    rw [sum, aPeriod]
  refine ⟨f, b, fPeriod, bPeriod, ?_, ?_⟩
  · intro k inside
    by_cases high : p ≤ k
    · have kMod : k-q < smaller := by omega
      rw [base k high (by omega), agree (k-q) kMod]
      exact (bPeriod (k-q)).symm.trans (congrArg b (by omega))
    · have klt : k < p := by omega
      rw [show f k = if k<q then b k else a (k-q) by simp only [f, Nat.mod_eq_of_lt klt]]
      split
      · rfl
      · have after : q ≤ k := by omega
        rw [agree (k-q) (by omega)]
        exact (bPeriod (k-q)).symm.trans (congrArg b (by omega))
  · rw [base cut (by omega) (Nat.le_refl _), ← difference]
    have atCut : b cut = b smaller := by
      rw [show cut = smaller+q by omega, bPeriod]
    rwa [atCut]
termination_by (p+q, q)
decreasing_by
  · rw [Nat.add_comm q p]
    exact Prod.Lex.right _ order
  · apply Prod.Lex.left
    omega

private def phaseBit (b : Bool) : Int := if b then 1 else 0

private theorem phaseBit_injective (a b : Bool) : phaseBit a = phaseBit b ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem prefixCharge_from_unit_potential (step : S → S) (potential : S → Int) (start : S)
    (n : Nat) :
    clockPrefixCharge step (fun state => 1 + potential (step state) - potential state) start n =
      (↑n : Int) + potential (clockOrbit step start n) - potential start := by
  induction n with
  | zero => simp [clockPrefixCharge, clockOrbit]
  | succ n ih =>
    simp only [clockPrefixCharge, clockOrbit, ih]
    rw [← Int.ofNat_add_ofNat]
    change (↑n : Int) + potential (clockOrbit step start n) - potential start +
        (1 + potential (step (clockOrbit step start n)) - potential (clockOrbit step start n)) =
      ((↑n : Int)+1) + potential (step (clockOrbit step start n)) - potential start
    omega

/-- Finite cycles of positive periods, at least one above one, can have their
first unequal cumulative charges at the last point of the Fine–Wilf prefix.
The step charges are nonnegative and each cycle has mean charge one. -/
theorem archiveClock_exactCycleCutoff_attained (p q : Nat)
    (pPos : 0 < p) (qPos : 0 < q) (separates : 1 < max p q) :
    let cut := p+q-Nat.gcd p q-1
    ∃ (step : TwoCycleStates p q → TwoCycleStates p q) (charge : TwoCycleStates p q → Int)
      (left right : TwoCycleStates p q),
      (∀ state, 0 ≤ charge state) ∧
      clockOrbit step left p = left ∧ clockOrbit step right q = right ∧
      clockPrefixCharge step charge left p = Int.ofNat p ∧
      clockPrefixCharge step charge right q = Int.ofNat q ∧
      (∀ k, k < cut → clockPrefixCharge step charge left k = clockPrefixCharge step charge right k) ∧
      clockPrefixCharge step charge left cut ≠ clockPrefixCharge step charge right cut := by
  let cut := p+q-Nat.gcd p q-1
  obtain ⟨f, g, fPeriod, gPeriod, early, mismatch⟩ := periodicSequences_first_disagree p q pPos qPos
  change ∃ (step : TwoCycleStates p q → TwoCycleStates p q) (charge : TwoCycleStates p q → Int)
      (left right : TwoCycleStates p q), _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      (∀ k, k < cut → _) ∧ _
  have cutPos : 0 < cut := by
    have dp := Nat.gcd_le_left q pPos
    have dq := Nat.gcd_le_right p qPos
    dsimp only [cut]
    omega
  have matchesFirst : f 0 = g 0 := early 0 cutPos
  have cyclesPositive (side : Bool) : 0 < cyclePeriod p q side := by
    cases side
    · exact pPos
    · exact qPos
  let step := cycleStep p q cyclesPositive
  let left := cycleStart p q cyclesPositive false
  let right := cycleStart p q cyclesPositive true
  let potential (s : TwoCycleStates p q) := phaseBit (if s.1 then g s.2.val else f s.2.val)
  let charge (s : TwoCycleStates p q) := 1 + potential (step s) - potential s
  have lReturn : clockOrbit step left p = left := by
    dsimp only [step, left]
    rw [clockOrbit_two_cycles p q cyclesPositive false p]
    simp only [cyclePeriod, Bool.false_eq_true, ite_false, Nat.mod_self, cycleStart]
  have rReturn : clockOrbit step right q = right := by
    dsimp only [step, right]
    rw [clockOrbit_two_cycles p q cyclesPositive true q]
    simp only [cyclePeriod, ite_true, Nat.mod_self, cycleStart]
  have evaluated (k : Nat) :
      clockPrefixCharge step charge left k = clockPrefixCharge step charge right k ↔ f k = g k := by
    have fMod := periodicWithin_eq_mod f (k+1) p pPos (fun i _ => fPeriod i) k (by omega)
    have gMod := periodicWithin_eq_mod g (k+1) q qPos (fun i _ => gPeriod i) k (by omega)
    rw [prefixCharge_from_unit_potential step potential left,
      prefixCharge_from_unit_potential step potential right]
    dsimp only [left, right, step]
    rw [clockOrbit_two_cycles p q cyclesPositive false k,
      clockOrbit_two_cycles p q cyclesPositive true k]
    simp only [potential, cyclePeriod, cycleStart, Bool.false_eq_true, ite_false, ite_true,
      ← fMod, ← gMod, matchesFirst]
    constructor
    · intro equation
      exact (phaseBit_injective _ _).mp (by omega)
    · intro same
      rw [same]
  refine ⟨step, charge, left, right, ?_, lReturn, rReturn, ?_, ?_, ?_, ?_⟩
  · intro s
    have bounded (x : TwoCycleStates p q) : 0 ≤ potential x ∧ potential x ≤ 1 := by
      unfold potential phaseBit
      split <;> split <;> decide
    have first := bounded s
    have next := bounded (step s)
    change 0 ≤ 1 + potential (step s) - potential s
    omega
  · rw [prefixCharge_from_unit_potential step potential left, lReturn, Int.add_sub_cancel]
    rfl
  · rw [prefixCharge_from_unit_potential step potential right, rReturn, Int.add_sub_cancel]
    rfl
  · exact fun k smaller => (evaluated k).mpr (early k smaller)
  · exact fun equal => mismatch ((evaluated cut).mp equal)

end Omega.Computability.ArchiveTables
