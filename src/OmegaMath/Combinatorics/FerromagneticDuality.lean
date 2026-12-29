/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Combinatorics.CycleDuality

/-!
Omega original.

The positive Walsh expansion on a triple incidence system. Taking the absolute value
of each cycle contribution gives a ferromagnetic partition sum after rescaling.
All inequalities are integral and include empty systems.
-/

noncomputable section

@[expose] public section

namespace Omega.FerromagneticDuality

open ClosedWord NotAllEqual TripleIncidence CycleDuality

variable {n m : Nat}

/-- The no-pair weight stays three. Each pair now contributes one. -/
def positiveWeight (j : Pick) : Int := Option.rec (Int.ofNat 3) (fun _ => Int.one) j

/-- Each monochromatic clause contributes three and each mixed clause one. -/
def spinWeight (e : Edge n) (x : Spin n) : Int :=
  power (Int.ofNat 3) (Nat.sub 1 (weight ⟨x (e .first), x (e .second), x (e .third)⟩))

/-- Product of local spin weights. -/
def boltzmann (m : Nat) : System n m → Spin n → Int :=
  Nat.rec (motive := fun j => System n j → Spin n → Int)
    (fun _ _ => Int.one) (fun j f E x => (spinWeight (E (hd j)) x).mul (f (tail E) x)) m

/-- Partition sum over all assignments. -/
def ferromagneticSum (E : System n m) : Int := spins n (boltzmann m E)

/-- Restrict the product of positive coefficients to the cycle space. -/
def positiveSummand (E : System n m) (C : ClauseChoice m) : Int :=
  keep (evenDegree E C) (coefficient positiveWeight m C)

private def positiveAtom (e : Edge n) (x : Spin n) (j : Pick) : Int :=
  (positiveWeight j).mul (sign (dot n (hits e j) x))

private theorem localPositive (e : Edge n) (x : Spin n) :
    Eq (four (positiveAtom e x)) (Int.two.mul (spinWeight e x)) :=
  let pair := fun a b : F2 => Int.one.mul (sign (a.add b))
  have pick (i j : Fin n) :
      Eq (Int.one.mul (sign (dot n (join (delta i) (delta j)) x))) (pair (x i) (x j)) :=
    congrArg (fun a => Int.one.mul (sign a))
      ((dot_join _ _ _).trans (Eq.map₂ F2.add (dot_delta i x) (dot_delta j x)))
  have expand (a b c : F2) :
      Eq ((((Int.ofNat 3).add (pair b c)).add (pair c a)).add (pair a b))
        (Int.two.mul (power (Int.ofNat 3) (Nat.sub 1 (weight ⟨a, b, c⟩)))) :=
    F2.rec (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b)
      (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b) a
  (Eq.map₂ Int.add (Eq.map₂ Int.add (Eq.map₂ Int.add
    (congrArg (fun a => (Int.ofNat 3).mul (sign a)) (dot_zero x))
    (pick (e .second) (e .third))) (pick (e .third) (e .first)))
      (pick (e .first) (e .second))).trans
      (expand _ _ _)

private def positiveTerm (E : System n m) (x : Spin n) (C : ClauseChoice m) : Int :=
  (coefficient positiveWeight m C).mul (sign (dot n (degree m E C) x))

private theorem positiveFactor (E : System n m.succ) (x : Spin n) (j : Pick) (C : ClauseChoice m) :
    Eq (positiveTerm E x (cons j C))
      ((positiveAtom (E (hd m)) x j).mul (positiveTerm (tail E) x C)) :=
  (congrArg (fun z => ((positiveWeight j).mul (coefficient positiveWeight m C)).mul z)
    ((congrArg sign (dot_join (hits (E (hd m)) j) (degree m (tail E) C) x)).trans
      (signAdd _ _))).trans (Int.mul_mul_mul_comm _ _ _ _)

private theorem expandPositive (E : System n m) (x : Spin n) :
    Eq (choices m (positiveTerm E x)) ((power Int.two m).mul (boltzmann m E x)) :=
  Nat.rec (motive := fun m => ∀ E : System n m,
      Eq (choices m (positiveTerm E x)) ((power Int.two m).mul (boltzmann m E x)))
    (fun _ => congrArg (fun a => Int.one.mul (sign a)) (dot_zero x))
    (fun m ih E =>
      let a := positiveAtom (E (hd m)) x
      let b := (power Int.two m).mul (boltzmann m (tail E) x)
      have step (j : Pick) : Eq (choices m (fun C => positiveTerm E x (cons j C))) (b.mul (a j)) :=
        (choices_congr _ (fun C => (a j).mul (positiveTerm (tail E) x C))
          (positiveFactor E x j)).trans
          ((choices_mul (a j) _).trans
            ((congrArg (a j).mul (ih (tail E))).trans (Int.mul_comm _ _)))
      (four_congr _ (fun j => b.mul (a j)) step).trans
        ((four_mul b a).trans ((Int.mul_comm b (four a)).trans
          ((congrArg (fun t => Int.mul t b) (localPositive (E (hd m)) x)).trans
            (Int.mul_mul_mul_comm _ _ _ _))))) m E

private theorem positiveFilter (E : System n m) (C : ClauseChoice m) :
    Eq (spins n (fun x => positiveTerm E x C)) ((power Int.two n).mul (positiveSummand E C)) :=
  let a := coefficient positiveWeight m C
  let b := power Int.two n
  have commute (v : Bool) : Eq (a.mul (keep v b)) (b.mul (keep v a)) :=
    Bool.rec ((Int.mul_zero a).trans (Int.mul_zero b).symm) (Int.mul_comm a b) v
  (spins_mul (coefficient positiveWeight m C) (fun x => sign (dot n (degree m E C) x))).trans
    ((Eq.map₂ Int.mul (Eq.refl (coefficient positiveWeight m C)) (walsh (degree m E C))).trans
      (commute _))

/-- The ferromagnetic dual identity with denominators cleared. -/
theorem ferromagneticDuality (E : System n m) :
    Eq ((power Int.two m).mul (ferromagneticSum E))
      ((power Int.two n).mul (choices m (positiveSummand E))) :=
  (spins_mul _ (boltzmann m E)).symm.trans
    ((spins_congr _ (fun x => choices m (positiveTerm E x))
      (fun x => (expandPositive E x).symm)).trans
      ((interchange (positiveTerm E)).trans
        ((choices_congr _ (fun C => (power Int.two n).mul (positiveSummand E C))
          (positiveFilter E)).trans
          (choices_mul _ _))))

/-- The coefficient of each even choice is exactly the corresponding
    unsigned power of three. -/
theorem positiveCoefficient (C : ClauseChoice m) :
    Eq (coefficient positiveWeight m C) (power (Int.ofNat 3) (m.sub (count m C))) :=
  Nat.rec (motive := fun m => ∀ C : ClauseChoice m,
      Eq (coefficient positiveWeight m C) (power (Int.ofNat 3) (m.sub (count m C))))
    (fun _ => rfl) (fun m ih C =>
      let k := count m (tail C)
      let z := power (Int.ofNat 3) (m.sub k)
      have step (j : Pick) : Eq ((positiveWeight j).mul z)
          (power (Int.ofNat 3) (m.succ.sub (Option.rec (motive := fun _ => Nat)
            k (fun _ => k.succ) j))) :=
        Option.rec (motive := fun j : Pick => Eq ((positiveWeight j).mul z)
          (power (Int.ofNat 3) (m.succ.sub (Option.rec (motive := fun _ => Nat)
            k (fun _ => k.succ) j))))
          (congrArg (power (Int.ofNat 3)) (Nat.succ_sub (count_le (tail C))).symm)
          (fun _ => (Int.one_mul z).trans
            (congrArg (power (Int.ofNat 3)) (Nat.succ_sub_succ m k).symm)) j
      (congrArg (positiveWeight (C (hd m))).mul (ih (tail C))).trans (step _)) m C

private theorem unitAbs (k : Nat) :
    Eq (power Int.one.neg k).natAbs 1 :=
  Nat.rec (motive := fun k => Eq (power Int.one.neg k).natAbs 1) rfl
    (fun k ih => (Int.natAbs_mul Int.one.neg (power Int.one.neg k)).trans
      ((Nat.one_mul _).trans ih)) k

/-- Absolute values commute with the parity filter. -/
theorem absoluteTerm (E : System n m) (C : ClauseChoice m) :
    Eq (Int.ofNat (summand E C).natAbs) (positiveSummand E C) :=
  let k := count m C
  let z := power (Int.ofNat 3) (m.sub k)
  have mag : Eq (Int.ofNat (signedWeight m k).natAbs) (coefficient positiveWeight m C) :=
    (congrArg Int.ofNat ((Int.natAbs_mul (power Int.one.neg k) z).trans
      ((congrArg (fun a : Nat => a.mul z.natAbs) (unitAbs k)).trans (Nat.one_mul _)))).trans
      ((congrArg (fun a : Int => Int.ofNat a.natAbs) (power_ofNat 3 (m.sub k))).trans
        ((power_ofNat 3 (m.sub k)).symm.trans (positiveCoefficient C).symm))
  Bool.rec (motive := fun b => Eq (Int.ofNat (keep b (signedWeight m k)).natAbs)
    (keep b (coefficient positiveWeight m C))) rfl mag (evenDegree E C)

private theorem monotoneChoices (f g : ClauseChoice m → Int)
    (h : ∀ C, (f C).le (g C)) : (choices m f).le (choices m g) :=
  Nat.rec (motive := fun m => ∀ f g : ClauseChoice m → Int,
      (∀ C, (f C).le (g C)) → (choices m f).le (choices m g))
    (fun _ _ h => h _) (fun _ ih f g h =>
      have step (j : Pick) := ih (fun C => f (cons j C)) (fun C => g (cons j C))
        (fun C => h (cons j C))
      Int.add_le_add (Int.add_le_add (Int.add_le_add (step .none) (step (.some .first)))
        (step (.some .second))) (step (.some .third))) m f g h

private theorem spinsNonneg (f : Spin n → Int)
    (h : ∀ x, Int.NonNeg (f x)) : Int.NonNeg (spins n f) :=
  Nat.rec (motive := fun n => ∀ f : Spin n → Int,
      (∀ x, Int.NonNeg (f x)) → Int.NonNeg (spins n f))
    (fun _ h => h _) (fun _ ih f h =>
      Int.nonneg_add (ih (fun x => f (cons .zero x)) (fun x => h (cons .zero x)))
        (ih (fun x => f (cons .one x)) (fun x => h (cons .one x)))) n f h

private theorem twoPower (k : Nat) :
    Eq (power Int.two k) (Int.ofNat ((Nat.pow 2 k).pred.succ)) :=
  (power_ofNat 2 k).trans (congrArg Int.ofNat
    (Nat.succ_pred_eq_of_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos k))).symm)

/-- Counting solutions gives a nonnegative integer. -/
theorem solutionCount_nonnegative (E : System n m) : Int.NonNeg (solutionCount E) :=
  spinsNonneg (indicator m E) (fun x => (indicatorSpec E x).elim
      (fun h => Eq.subst (motive := Int.NonNeg) h.right.symm (Int.NonNeg.mk 1))
      (fun h => Eq.subst (motive := Int.NonNeg) h.right.symm (Int.NonNeg.mk 0)))

/-- The signed sum is nonnegative, as it counts solutions after
    multiplication by a positive power of two. -/
theorem signedNonnegative (E : System n m) : Int.NonNeg (choices m (summand E)) :=
  have h4 : Int.NonNeg (power (Int.ofNat 4) m) :=
    Eq.subst (motive := Int.NonNeg) (power_ofNat 4 m).symm (Int.NonNeg.mk _)
  have id := (cycleDuality E).trans ((Int.mul_comm _ _).trans
    (congrArg (choices m (summand E)).mul (twoPower n)))
  (Int.nonneg_mul_ofNat_succ _ _).mp
    (Eq.subst (motive := Int.NonNeg) id (Int.nonneg_mul h4 (solutionCount_nonnegative E)))

/-- The two cycle evaluations bound the cancellation ratio. -/
theorem signBounds (E : System n m) :
    And (Int.zero.le (choices m (summand E)))
      ((choices m (summand E)).le (choices m (positiveSummand E))) :=
  ⟨Eq.subst (motive := Int.NonNeg) (Int.sub_zero _).symm (signedNonnegative E),
    monotoneChoices _ _ (fun C => Eq.subst (motive := (summand E C).le)
      (absoluteTerm E C) Int.le_natAbs)⟩

private theorem scaleTwo (k : Nat) (a b : Int) :
    Iff (((power Int.two k).mul a).le ((power Int.two k).mul b)) (a.le b) :=
  have step (x : Int) := (Int.mul_comm (power Int.two k) x).trans
    (congrArg x.mul (twoPower k))
  Eq.subst (motive := fun p => Iff p (a.le b))
    (Eq.map₂ Int.le (step a) (step b)).symm
    (Int.le_mul_ofNat_succ a b (Nat.pow 2 k).pred)

/-- Equivalently, the ferromagnetic partition function dominates the
    number of satisfying assignments multiplied by two per clause. -/
theorem normalizedBound (E : System n m) :
    ((power Int.two m).mul (solutionCount E)).le (ferromagneticSum E) :=
  have factor : Eq ((power Int.two m).mul (power Int.two m)) (power (Int.ofNat 4) m) :=
    (Eq.map₂ Int.mul (power_ofNat 2 m) (power_ofNat 2 m)).trans
      ((congrArg Int.ofNat (Nat.mul_pow 2 2 m).symm).trans (power_ofNat 4 m).symm)
  have signed := (Int.mul_assoc (power Int.two m) (power Int.two m) (solutionCount E)).symm.trans
    ((congrArg (fun a : Int => a.mul (solutionCount E)) factor).trans (cycleDuality E))
  (scaleTwo m _ _).mp (Eq.subst (motive := fun p => p)
    (Eq.map₂ Int.le signed (ferromagneticDuality E)).symm
    ((scaleTwo n _ _).mpr (signBounds E).right))

end Omega.FerromagneticDuality
