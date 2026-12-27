/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.ContinuedFraction.Convergents
public import OmegaMath.Arithmetic.Euclidean.Coprime

/-!
Omega original.

Continued fractions with a constant coefficient. The coefficient two gives the Pell numbers
and their companions, whose ratios are the convergents of `[1; 2, 2, …, 2]`.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic.ContinuedFraction

open Omega

/-! ### A constant coefficient -/

/-- The sequence with first two terms `x` and `y` in which each later term is `a` times
its predecessor plus the term before. -/
def linearRecurrence (a x y n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun x _ => x)
    (fun _ next x y => next y ((a.mul y).add x)) n x y

/-- The defining recurrence `X(n+2) = a·X(n+1) + X(n)`. -/
theorem linearRecurrence_add_two (a x y n : Nat) :
    Eq (linearRecurrence a x y n.succ.succ)
      ((a.mul (linearRecurrence a x y n.succ)).add (linearRecurrence a x y n)) :=
  Nat.rec (motive := fun n => ∀ x y, Eq (linearRecurrence a x y n.succ.succ)
      ((a.mul (linearRecurrence a x y n.succ)).add (linearRecurrence a x y n)))
    (fun _ _ => rfl) (fun _ ih x y => ih y ((a.mul y).add x)) n x y

/-- The coefficient list with `n` entries equal to `a`. -/
def constantCoefficients (a n : Nat) : NatList :=
  Nat.rec (motive := fun _ => NatList) .nil (fun _ rest => .cons a rest) n

private theorem count_constant (a n : Nat) :
    Eq (coefficientCount (constantCoefficients a n)) n :=
  Nat.rec (motive := fun n => Eq (coefficientCount (constantCoefficients a n)) n) rfl
    (fun _ ih => congrArg Nat.succ ih) n

/-- Applying the coefficient `a` to a pair of continuants `n` times runs both coordinates
through the recurrence with coefficient `a`. -/
theorem run_constantCoefficients (a n : Nat) (pair : ConvergentPair) :
    let num := linearRecurrence a pair.previous.numerator pair.current.numerator
    let den := linearRecurrence a pair.previous.denominator pair.current.denominator
    Eq (ConvergentPair.run (constantCoefficients a n) pair)
      ⟨⟨num n.succ, den n.succ⟩, ⟨num n, den n⟩⟩ :=
  Nat.rec (motive := fun n => ∀ pair : ConvergentPair,
      Eq (ConvergentPair.run (constantCoefficients a n) pair)
        ⟨⟨linearRecurrence a pair.previous.numerator pair.current.numerator n.succ,
          linearRecurrence a pair.previous.denominator pair.current.denominator n.succ⟩,
          ⟨linearRecurrence a pair.previous.numerator pair.current.numerator n,
          linearRecurrence a pair.previous.denominator pair.current.denominator n⟩⟩)
    (fun _ => rfl) (fun _ ih pair => ih (pair.step a)) n pair

/-- For `U(0) = 0`, `U(1) = 1` and `U(n+2) = a·U(n+1) + U(n)`,
`U(n+2)·U(n) − U(n+1)² = (−1)^(n+1)`. -/
theorem linearRecurrence_determinant (a n : Nat) :
    let U := linearRecurrence a Nat.zero Nat.one
    Eq (((Int.ofNat (U n.succ.succ)).mul (Int.ofNat (U n))).sub
      ((Int.ofNat (U n.succ)).mul (Int.ofNat (U n.succ)))) (alternatingSign n.succ) :=
  let coeffs := constantCoefficients a n.succ
  (@Int.subNatNat_eq_coe _ _).symm.trans
    ((congrArg ConvergentPair.determinant
      (run_constantCoefficients a n.succ ConvergentPair.initial)).symm.trans
      ((eulerWallis coeffs).trans (congrArg alternatingSign (count_constant a n.succ))))

/-! ### Pell numbers and their companions -/

/-- The Pell numbers `0, 1, 2, 5, 12, …`. -/
def pell : Nat → Nat := linearRecurrence Nat.one.succ Nat.zero Nat.one

/-- The companion Pell numbers `1, 1, 3, 7, 17, …`. -/
def companionPell : Nat → Nat := linearRecurrence Nat.one.succ Nat.one Nat.one

/-- `P(n+2) = 2·P(n+1) + P(n)`. -/
theorem pell_add_two (n : Nat) :
    Eq (pell n.succ.succ) ((Nat.one.succ.mul (pell n.succ)).add (pell n)) :=
  linearRecurrence_add_two _ _ _ n

/-- `Q(n+2) = 2·Q(n+1) + Q(n)`. -/
theorem companionPell_add_two (n : Nat) :
    Eq (companionPell n.succ.succ)
      ((Nat.one.succ.mul (companionPell n.succ)).add (companionPell n)) :=
  linearRecurrence_add_two _ _ _ n

private theorem double (n : Nat) : Eq (Nat.one.succ.mul n) (n.add n) :=
  (Nat.succ_mul Nat.one n).trans (congrArg (fun t : Nat => t.add n) (Nat.one_mul n))

private theorem twice_add (x y : Nat) :
    Eq ((Nat.one.succ.mul x).add y) (x.add (x.add y)) :=
  (congrArg (fun t : Nat => t.add y) (double x)).trans (Nat.add_assoc x x y)

/-- One step of the Pell pair: `P(n+1) = P(n) + Q(n)` and `Q(n+1) = 2·P(n) + Q(n)`. -/
theorem pell_companion_step (n : Nat) :
    And (Eq (pell n.succ) ((pell n).add (companionPell n)))
      (Eq (companionPell n.succ) ((Nat.one.succ.mul (pell n)).add (companionPell n))) :=
  Nat.rec (motive := fun n =>
      And (Eq (pell n.succ) ((pell n).add (companionPell n)))
        (Eq (companionPell n.succ) ((Nat.one.succ.mul (pell n)).add (companionPell n))))
    (And.intro rfl rfl)
    (fun n ih =>
      let p := pell n
      let q := companionPell n
      let p' := pell n.succ
      let q' := companionPell n.succ
      have sumP : Eq (p'.add p) q' :=
        (Nat.add_comm p' p).trans ((congrArg p.add ih.left).trans
          ((twice_add p q).symm.trans ih.right.symm))
      have sumQ : Eq (q'.add q) (Nat.one.succ.mul p') :=
        (congrArg (fun t : Nat => t.add q) ih.right).trans
          ((Nat.add_assoc (Nat.one.succ.mul p) q q).trans
            ((congrArg (Nat.one.succ.mul p).add (double q).symm).trans
              ((Nat.mul_add Nat.one.succ p q).symm.trans
                (congrArg Nat.one.succ.mul ih.left).symm)))
      And.intro
        ((pell_add_two n).trans ((twice_add p' p).trans (congrArg p'.add sumP)))
        ((companionPell_add_two n).trans ((twice_add q' q).trans
          ((congrArg q'.add sumQ).trans (Nat.add_comm q' (Nat.one.succ.mul p')))))) n

/-- The convergent of `[1; 2, …, 2]` with `n` twos is `Q(n+1) / P(n+1)`, and the pair before
it is `Q(n) / P(n)`. -/
theorem convergentPair_one_twos (n : Nat) :
    Eq (convergentPair (.cons Nat.one (constantCoefficients Nat.one.succ n)))
      ⟨⟨companionPell n.succ, pell n.succ⟩, ⟨companionPell n, pell n⟩⟩ :=
  run_constantCoefficients Nat.one.succ n (ConvergentPair.initial.step Nat.one)

/-- Let `p(0) = q(0) = 1`, `p(k+1) = p(k) + 2·q(k)` and `q(k+1) = p(k) + q(k)`. Then
`p(k) = Q(k+1)` and `q(k) = P(k+1)` for the companion Pell numbers `Q` and Pell numbers `P`. -/
theorem pell_machine_eq (p q : Nat → Nat)
    (p0 : Eq (p Nat.zero) Nat.one) (q0 : Eq (q Nat.zero) Nat.one)
    (hp : ∀ k : Nat, Eq (p k.succ) ((p k).add (Nat.one.succ.mul (q k))))
    (hq : ∀ k : Nat, Eq (q k.succ) ((p k).add (q k))) (k : Nat) :
    And (Eq (p k) (companionPell k.succ)) (Eq (q k) (pell k.succ)) :=
  Nat.rec (motive := fun k => And (Eq (p k) (companionPell k.succ)) (Eq (q k) (pell k.succ)))
    (And.intro p0 q0)
    (fun k ih =>
      let step := pell_companion_step k.succ
      And.intro
        ((hp k).trans ((Nat.add_comm _ _).trans
          ((Eq.map₂ (fun x y => (Nat.one.succ.mul x).add y) ih.right ih.left).trans
            step.right.symm)))
        ((hq k).trans ((Nat.add_comm _ _).trans
          ((Eq.map₂ Nat.add ih.right ih.left).trans step.left.symm)))) k

/-- For the same two sequences, the convergent of `[1; 2, …, 2]` with `k` twos is
`p(k) / q(k)`. -/
theorem convergentPair_one_twos_eq (p q : Nat → Nat)
    (p0 : Eq (p Nat.zero) Nat.one) (q0 : Eq (q Nat.zero) Nat.one)
    (hp : ∀ k : Nat, Eq (p k.succ) ((p k).add (Nat.one.succ.mul (q k))))
    (hq : ∀ k : Nat, Eq (q k.succ) ((p k).add (q k))) (k : Nat) :
    Eq (convergentPair (.cons Nat.one (constantCoefficients Nat.one.succ k))).current
      ⟨p k, q k⟩ :=
  let same := pell_machine_eq p q p0 q0 hp hq k
  (congrArg ConvergentPair.current (convergentPair_one_twos k)).trans
    (Eq.map₂ Convergent.mk same.left.symm same.right.symm)

/-- The Pell number and its companion with the same index are coprime. -/
theorem pell_companion_coprime (n : Nat) :
    Eq (gcd (pell n) (companionPell n)) Nat.one :=
  Nat.rec (motive := fun n => Eq (gcd (pell n) (companionPell n)) Nat.one)
    (gcd_one_right Nat.zero)
    (fun n _ => (gcd_eq_one_iff _ _).mpr (fun d hp hq =>
      let pair := convergentPair_one_twos n
      convergent_coprime (.cons Nat.one (constantCoefficients Nat.one.succ n)) d
        (Eq.subst (motive := fun x : ConvergentPair => Dvd d x.current.numerator) pair.symm hq)
        (Eq.subst (motive := fun x : ConvergentPair => Dvd d x.current.denominator)
          pair.symm hp))) n

/-- The silver Pell determinant `P(n+2)·P(n) − P(n+1)² = (−1)^(n+1)`. -/
theorem pell_determinant (n : Nat) :
    Eq (((Int.ofNat (pell n.succ.succ)).mul (Int.ofNat (pell n))).sub
      ((Int.ofNat (pell n.succ)).mul (Int.ofNat (pell n.succ)))) (alternatingSign n.succ) :=
  linearRecurrence_determinant Nat.one.succ n

private theorem cross (n : Nat) :
    Eq (Int.subNatNat ((companionPell n.succ).mul (pell n))
      ((companionPell n).mul (pell n.succ))) (alternatingSign n.succ) :=
  let twos := constantCoefficients Nat.one.succ n
  (congrArg ConvergentPair.determinant (convergentPair_one_twos n)).symm.trans
    ((eulerWallis (.cons Nat.one twos)).trans
      (congrArg (fun k : Nat => alternatingSign k.succ) (count_constant Nat.one.succ n)))

/-- Neighbouring ratios `Q/P` have cross determinant
`Q(n+1)·P(n) − Q(n)·P(n+1) = (−1)^(n+1)`. -/
theorem pell_companion_cross_determinant (n : Nat) :
    Eq (((Int.ofNat (companionPell n.succ)).mul (Int.ofNat (pell n))).sub
      ((Int.ofNat (companionPell n)).mul (Int.ofNat (pell n.succ)))) (alternatingSign n.succ) :=
  (@Int.subNatNat_eq_coe _ _).symm.trans (cross n)

/-- The Pell equation `Q(n)² − 2·P(n)² = (−1)^n`. -/
theorem companionPell_norm (n : Nat) :
    Eq (((Int.ofNat (companionPell n)).mul (Int.ofNat (companionPell n))).sub
      ((Int.ofNat Nat.one.succ).mul ((Int.ofNat (pell n)).mul (Int.ofNat (pell n)))))
      (alternatingSign n) :=
  let p := pell n
  let q := companionPell n
  let square := q.mul q
  let twice := Nat.one.succ.mul (p.mul p)
  let common := q.mul p
  have left : Eq ((companionPell n.succ).mul p) (twice.add common) :=
    (congrArg (fun t : Nat => t.mul p) (pell_companion_step n).right).trans
      ((Nat.add_mul (Nat.one.succ.mul p) q p).trans
        (congrArg (fun t : Nat => t.add common) (Nat.mul_assoc Nat.one.succ p p)))
  have right : Eq (q.mul (pell n.succ)) (square.add common) :=
    (congrArg q.mul (pell_companion_step n).left).trans
      ((Nat.mul_add q p q).trans (Nat.add_comm common square))
  have reversed : Eq ((Int.ofNat twice).sub (Int.ofNat square)) (alternatingSign n).neg :=
    (@Int.subNatNat_eq_coe twice square).symm.trans
      ((Int.subNatNat_add_add twice square common).symm.trans
        ((Eq.map₂ Int.subNatNat left right).symm.trans (cross n)))
  (Int.neg_sub (Int.ofNat twice) (Int.ofNat square)).symm.trans
    ((congrArg Int.neg reversed).trans (Int.neg_neg (alternatingSign n)))

end Omega.Arithmetic.ContinuedFraction
