/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.IntervalMachine.Arithmetic
public import OmegaMath.Arithmetic.RatioInterval.Sequence.QuadraticPowers

/-!
Omega original.

Machines whose state is one fraction `p / q`: each step emits the interval between `p / q` and the
next fraction of the recurrence of `(a + b√D)^(k+1)`, and hands over the next fraction. For
`D = 2`, `a = b = 1` the start `1 / 1` gives nested intervals of width at most `2^-k`, and the
starts `1 / m` with `m ≥ 2` do not.
-/

noncomputable section

@[expose] public section

namespace Omega.IntervalMachine

open Omega FiniteRatio
open Omega.Arithmetic.ContinuedFraction (Convergent)
open Omega.Arithmetic.QuadraticPowers (approximant)

/-- The fraction after `x`: multiplication of `p + q√D` by `a + b√D`. -/
def nextFraction (D a b : Nat) (x : Convergent) : Convergent :=
  ⟨(a.mul x.numerator).add ((D.mul b).mul x.denominator),
    (b.mul x.numerator).add (a.mul x.denominator)⟩

/-- The interval between a fraction and the next one. -/
def betweenFractions (D a b : Nat) (x : Convergent) : RatioInterval :=
  let y := nextFraction D a b x
  ⟨min (natDiv x.numerator x.denominator) (natDiv y.numerator y.denominator),
    max (natDiv x.numerator x.denominator) (natDiv y.numerator y.denominator)⟩

/-- The machine with the start `x` that emits the interval between the present fraction and the
next one and hands over the next one. -/
def quadratic (D a b : Nat) (x : Convergent) : Machine RatioInterval Convergent :=
  ⟨x, fun y => Prod.mk (betweenFractions D a b y) (Option.some (nextFraction D a b y))⟩

/-- Started in `a / b`, the machine reads out the intervals between the fractions of
`(a + b√D)^(k+1)`. -/
theorem reads_quadratic (D a b : Nat) :
    (quadratic D a b ⟨a, b⟩).Reads (RatioInterval.QuadraticPowers.interval D a b) := fun k =>
  let M := quadratic D a b ⟨a, b⟩
  have run : Eq (M.state k) (Option.some (approximant D a b k)) :=
    Nat.rec (motive := fun k => Eq (M.state k) (Option.some (approximant D a b k))) rfl
      (fun _ ih => congrArg M.advance ih) k
  congrArg (Option.map M.output) run

/-- For `D ≥ 2`, `a > 0` and `c = D b² - a² > 0`, the machine started in `a / b` is ordered, nested
and at most `2^-k` wide at step `k` exactly when `c ≤ 2ab`. -/
theorem isDyadic_quadratic_iff {D a b c : Nat} (h : Eq ((a.mul a).add c) (D.mul (b.mul b)))
    (ha : Nat.lt Nat.zero a) (hc : Nat.lt Nat.zero c) (hD : Nat.le Nat.one.succ D) :
    Iff (IsDyadic (quadratic D a b ⟨a, b⟩)) (Nat.le c ((a.add a).mul b)) :=
  (isDyadic_iff_of_reads (reads_quadratic D a b)).trans
    (RatioInterval.QuadraticPowers.isDyadic_interval_iff h ha hc hD)

/-- The machine of the Pell fractions, from the start `x`. -/
def pell (x : Convergent) : Machine RatioInterval Convergent :=
  quadratic Nat.one.succ Nat.one Nat.one x

/-- **The Pell machine.** From the start `1 / 1` its intervals `[1, 3/2], [7/5, 3/2], …` are
ordered, nested and at most `2^-k` wide at step `k`. -/
theorem isDyadic_pell : IsDyadic (pell ⟨Nat.one, Nat.one⟩) :=
  (isDyadic_quadratic_iff (c := Nat.one) rfl Nat.zero_lt_one Nat.zero_lt_one
    (Nat.le_refl _)).mpr (Nat.le_succ Nat.one)

/-- **Not every start works.** With the same step and a start `1 / m`, `m ≥ 2`, the first interval
from `1 / m` to `(1 + 2 m) / (1 + m)` is already wider than one. -/
theorem not_isDyadic_pell {m : Nat} (hm : Nat.le Nat.one.succ m) :
    Not (IsDyadic (pell ⟨Nat.one, m⟩)) := fun h =>
  let N := pell ⟨Nat.one, m⟩
  let two := Nat.one.succ
  let y := nextFraction two Nat.one Nat.one ⟨Nat.one, m⟩
  let p := natDiv Nat.one m
  let q := natDiv y.numerator y.denominator
  have pos : Nat.lt Nat.zero m := Nat.le_trans (Nat.zero_lt_succ _) hm
  have den : Eq y.denominator m.succ :=
    (Nat.add_comm (Nat.one.mul Nat.one) (Nat.one.mul m)).trans (congrArg Nat.succ (Nat.one_mul m))
  have dpos : Nat.lt Nat.zero y.denominator :=
    Eq.subst (motive := Nat.lt Nat.zero) den.symm (Nat.zero_lt_succ m)
  have rate := ((isDyadic_iff_orbit N).mp h Nat.zero ⟨Nat.one, m⟩ rfl).left.right
  have small : Le (q.sub p) (dyadic Nat.zero) := FiniteRatio.le_trans
    (FiniteRatio.add_le_add (FiniteRatio.le_max_right p q)
      (FiniteRatio.neg_le_neg (FiniteRatio.min_le_left p q)))
    (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) rate)
  have crossed : Nat.le (y.numerator.mul (m.mul Nat.one))
      (((Nat.one.mul Nat.one).add (Nat.one.mul m)).mul y.denominator) :=
    (natDiv_le_iff dpos (Arithmetic.mul_pos pos Nat.zero_lt_one)).mp
      (FiniteRatio.le_congr (equivalent_refl q)
        (natDiv_add Nat.one Nat.one pos Nat.zero_lt_one) (FiniteRatio.sub_le_iff_le_add.mp small))
  have num : Eq y.numerator (y.denominator.add m) :=
    (congrArg (Nat.add Nat.one) ((Nat.two_mul m).trans
      (congrArg (fun x : Nat => x.add m) (Nat.one_mul m).symm))).trans
      (Nat.add_assoc Nat.one (Nat.one.mul m) m).symm
  have left : Eq (y.numerator.mul (m.mul Nat.one))
      ((y.denominator.mul m).add (m.mul m)) :=
    (congrArg y.numerator.mul (Nat.mul_one m)).trans
      ((congrArg (fun x : Nat => x.mul m) num).trans (Nat.add_mul y.denominator m m))
  have right : Eq (y.denominator.mul y.denominator)
      ((y.denominator.mul m).add m.succ) :=
    (congrArg y.denominator.mul den).trans ((Nat.mul_succ y.denominator m).trans
      (congrArg (Nat.add (y.denominator.mul m)) den))
  have square : Nat.lt m.succ (m.mul m) := Nat.le_trans (Nat.add_le_add_left hm m)
    (Eq.subst (motive := fun x => Nat.le x (m.mul m)) (Nat.two_mul m) (Nat.mul_le_mul_right m hm))
  Nat.not_le_of_lt (Eq.subst (motive := fun x => Nat.lt x (y.numerator.mul (m.mul Nat.one)))
    right.symm (Eq.subst (motive := Nat.lt _) left.symm (Nat.add_lt_add_left square _))) crossed

end Omega.IntervalMachine
