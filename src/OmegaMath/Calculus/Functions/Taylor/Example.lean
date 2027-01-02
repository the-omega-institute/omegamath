/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Elementary.Application
public import OmegaMath.Calculus.Functions.Elementary.ExpressionIntegral
public import OmegaMath.Calculus.Functions.Elementary.Logarithm
public import OmegaMath.Calculus.Functions.Exponential.Basic
public import OmegaMath.Calculus.Functions.Taylor.Expression
public import OmegaMath.Calculus.Functions.Taylor.Polynomial

/-!
Omega original.

Worked expressions. The check of `1 / (x² - x + 1)` on `[0, 1]` fails at level zero, where the
denominator is evaluated on the whole interval, and passes at level one, where the interval is cut
into halves. The reciprocal of `x` on `[0, 1]` passes at no level. The derivative of `x log x - x`
is `log x`, so the integral of the logarithm is a difference of values of this expression. The
central second difference of the exponential function at zero differs from `exp 0` by at most
`h² / 4` for every rational step `h ≠ 0` between `-1` and `1`.
-/

noncomputable section

@[expose] public section

namespace Omega.Elementary.Example

open Omega.Polynomial (Variables prove e0 e1)
open FiniteRatio (Le Lt Equivalent zero one natDiv equivalent_refl equivalent_trans)
open RatioInterval (Mem Inside Ordered Overlap point ball inside_refl)
open RatioPolynomial (ratiosLaws)
open JetSeq (factorial)
open Integral (StreamExtension)

/-- The interval `[0, 1]`. -/
def unit : RatioInterval := ⟨zero, one⟩

/-- The expression `1 / (x² - x + 1)`. -/
def rational : Expression standard.Symbol :=
  .apply StandardSymbol.reciprocal (.add (.add (.mul .var .var) (.neg .var)) (.const one))

/-- The expression `√(1 + exp x)`. -/
def root : Expression standard.Symbol :=
  .apply StandardSymbol.sqrt (.add (.const one) (.apply StandardSymbol.exp .var))

/-- On the whole interval `[0, 1]` the computed denominator `x² - x + 1` contains zero. -/
theorem check_rational_zero : Eq (standard.check Nat.zero unit rational) Bool.false := rfl

/-- On the two halves of `[0, 1]` the computed denominator `x² - x + 1` is positive. -/
theorem check_rational_one : Eq (standard.check Nat.zero.succ unit rational) Bool.true := rfl

/-- The expression `√(1 + exp x)` passes its check on `[0, 1]` at level two. -/
theorem check_root : Eq (standard.check Nat.zero.succ.succ unit root) Bool.true := rfl

/-- At no level of refinement does `1 / x` pass its check on `[0, 1]`. -/
theorem check_reciprocal_unit (k : Nat) :
    Not (Eq (standard.check k unit (.apply StandardSymbol.reciprocal .var)) Bool.true) := fun h =>
  ((exists_check_reciprocal_iff (D := unit) (FiniteRatio.le_of_lt FiniteRatio.zero_lt_one)).mp
    (Exists.intro k h)).right.elim (fun _ hδ =>
      FiniteRatio.lt_irrefl zero (FiniteRatio.lt_of_lt_of_le hδ.left (hδ.right Nat.zero rfl zero
        (And.intro (FiniteRatio.le_refl _) (FiniteRatio.le_of_lt FiniteRatio.zero_lt_one))
        Nat.zero)))

/-- The expression `x log x - x`. -/
def logPrimitive : Expression standardWithLog.Symbol :=
  .add (.mul .var (logOf .var)) (.neg .var)

variable {D : RatioInterval} {k : Nat}

/-- If `log x` passes its check on `D`, then `D` has positive endpoints. -/
theorem isPositive_of_check (o : Ordered D)
    (h : Eq (standardWithLog.check k D (logOf .var)) Bool.true) : Eq (isPositive D) Bool.true :=
  let R := (StreamExtension.identity D).range k
  have low : Lt zero R.lower := (isPositive_iff.mp
    (Bool.and_parts (a := Bool.true) (b := isPositive R) h).right).left
  have start : Le R.lower D.lower := ((StreamExtension.identity D).staysIn_range k o D.lower
    (RatioInterval.Sequence.left_inside o) Nat.zero).right
  have pos := FiniteRatio.lt_of_lt_of_le low start
  isPositive_iff.mpr (And.intro pos (FiniteRatio.lt_of_lt_of_le pos o))

/-- Where `log x` passes its check, the symbolic derivative of `x log x - x` has the values of
`log x`. -/
theorem derivative_logPrimitive (o : Ordered D)
    (h : Eq (standardWithLog.check k D (logOf .var)) Bool.true) :
    (standardWithLog.value k D (standardWithLog.derivative logPrimitive)).Agree
      (standardWithLog.value k D (logOf .var)) D :=
  let L := standardWithLog
  let ln := L.value k D (logOf .var)
  have pos := isPositive_iff.mp (isPositive_of_check o h)
  have hi : Eq (L.check k D (inverseOf .var)) Bool.true :=
    (Bool.and_parts (Library.check_derivative (logOf .var) h)).left
  have a : Eq (L.test (Option.some StandardSymbol.reciprocal) D) Bool.true :=
    avoidsZero_iff.mpr (Or.inl pos)
  StreamExtension.Agree.of_mem (inside_refl D) (inside_refl D) (fun x hx n =>
    have hr : Mem (ln.value x n).lower (ln.value x n) := RatioInterval.mem_lower _
    have unit : Mem one ((StreamExtension.constant D one).value x n) := RatioInterval.mem_point one
    have id : Mem x ((StreamExtension.identity D).value x n) := RatioInterval.mem_point x
    have hp : Not (Equivalent x zero) :=
      FiniteRatio.ne_zero_of_pos (FiniteRatio.lt_of_lt_of_le pos.left hx.left)
    have meet := Library.agree_apply_var (L := L) o hi a x hx n
    have inverse : Mem x.inv ((L.value k D (inverseOf .var)).value x n) :=
      (RatioInterval.mem_iff_of_ordered
        ((L.value k D (inverseOf .var)).ordered_value hx n)).mpr meet
    Exists.intro _ (And.intro (RatioInterval.mem_congr
      (equivalent_trans (FiniteRatio.add_congr (FiniteRatio.add_congr (FiniteRatio.one_mul _)
        (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _) (ratiosLaws.mul_one _))
          (FiniteRatio.mul_inv_cancel_of_ne hp))) (equivalent_refl _))
        (prove rationalRing rationalRingLaws
          (.cons (ln.value x n).lower (Variables.nil rationalRing))
          (.sub (.add e0 .one) .one) e0 rfl))
      (StreamExtension.mem_value_add hx (StreamExtension.mem_value_add hx
        (RatioInterval.mem_mul unit hr)
          (RatioInterval.mem_mul id (RatioInterval.mem_mul inverse unit)))
        (RatioInterval.mem_neg_iff.mpr unit))) hr))

/-- The integral of the logarithm from `a` to `b` is `(b log b - b) - (a log a - a)`. -/
theorem integral_log (o : Ordered D)
    (h : Eq (standardWithLog.check k D (logOf .var)) Bool.true) {a b : FiniteRatio} (hab : Le a b)
    (i : Inside ⟨a, b⟩ D) :
    RatioInterval.Sequence.Overlap ((standardWithLog.value k D (logOf .var)).integral a b)
      ((standardWithLog.value k D logPrimitive).difference b a) :=
  ((Library.primitive_derivative o logPrimitive (Bool.and_join h rfl)).of_agree
    (inside_refl D) (inside_refl D)
    (fun _ hx => (standardWithLog.value k D logPrimitive).convergent_value hx)
    (derivative_logPrimitive o h)).overlap_integral hab i

/-- The interval `[-1, 1]`. -/
def symmetricUnit : RatioInterval := ⟨one.neg, one⟩

/-- For every rational `h ≠ 0` between `-1` and `1` the number `(exp h + exp(-h) - 2 exp 0) / h²`
differs from `exp 0` by at most `3 h² / 12 = h² / 4`. -/
theorem secondDifference_exp {h : FiniteRatio} (hh : Not (Equivalent h zero))
    (hl : Inside (point (zero.sub h)) symmetricUnit)
    (hu : Inside (point (zero.add h)) symmetricUnit) (m : Nat) :
    let two := Nat.zero.succ.succ
    Overlap (((point (h.mul h).inv).mul
          ((PowerSeries.exp symmetricUnit).secondDifference zero h m)).add
        ((PowerSeries.exp symmetricUnit).value zero m).neg)
      (ball (((h.mul h).mul (natDiv two (factorial two.succ.succ))).mul
        (natDiv two.succ Nat.one))) :=
  have c : StreamExtension.Successive (fun _ => PowerSeries.exp symmetricUnit)
      Nat.zero.succ.succ.succ.succ symmetricUnit := fun _ _ => PowerSeries.primitive_exp _ _
  have bound : Le (((PowerSeries.exp symmetricUnit).map Nat.zero.succ.succ.succ).toFun
      symmetricUnit).magnitude (natDiv Nat.zero.succ.succ.succ Nat.one) :=
    FiniteRatio.ble_iff.mp rfl
  have square : Le zero ((h.mul h).mul (natDiv Nat.zero.succ.succ
      (factorial Nat.zero.succ.succ.succ.succ))) :=
    FiniteRatio.mul_nonneg (FiniteRatio.square_nonneg h) (FiniteRatio.natDiv_nonneg _ _)
  have l := FiniteRatio.mul_le_mul_of_nonneg_left square bound
  RatioInterval.Sequence.overlap_mono
    (c.secondDifference_explicit (inside_refl _) hh (inside_refl _) hl hu
      Nat.zero.succ.succ.succ m) (inside_refl _) (And.intro (FiniteRatio.neg_le_neg l) l)

end Omega.Elementary.Example
