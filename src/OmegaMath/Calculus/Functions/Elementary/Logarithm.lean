/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Elementary.Adjoin
public import OmegaMath.Calculus.Functions.Elementary.Margin
public import OmegaMath.Calculus.Functions.Logarithm.Basic

/-!
Omega original.

The logarithm as a further function for expressions. Its test is that the interval has positive
endpoints, its derivative is `1 / x`. The library obtained from the standard one contains the
reciprocal, the square root, the exponential function, the sine, the cosine and the logarithm.
-/

noncomputable section

@[expose] public section

namespace Omega.Elementary

open FiniteRatio (Le Lt zero one equivalent_refl)
open RatioInterval (Mem Inside Ordered Overlap AvoidsZero point widen inside_trans)
open Integral (StreamExtension)
open Logarithm (log span integral offset)

private theorem gap_mono {E J : RatioInterval} (h : AvoidsZero J) (o : Ordered E)
    (i : Inside E J) : Le (Integral.gap J) (Integral.gap E) :=
  FiniteRatio.le_min
    (Integral.gap_le_abs h (And.intro i.left (FiniteRatio.le_trans o i.right)))
    (Integral.gap_le_abs h (And.intro (FiniteRatio.le_trans i.left o) i.right))

private theorem share_mono {a b c d : FiniteRatio} (hd : Le zero d) (ha : Le zero a) (h : Le a b)
    (l : Le d c) : Le (d.mul (b.add one).inv) (c.mul (a.add one).inv) :=
  have pa : Lt zero (a.add one) := FiniteRatio.lt_of_le_of_lt ha
    (FiniteRatio.lt_add_of_pos FiniteRatio.zero_lt_one a)
  have s := FiniteRatio.add_le_add_right h one
  FiniteRatio.mul_le_mul l (FiniteRatio.inv_le_inv_of_pos pa s)
    (FiniteRatio.le_of_lt (FiniteRatio.inv_pos_iff.mpr (FiniteRatio.lt_of_lt_of_le pa s)))
    (FiniteRatio.le_trans hd l)

/-- One rate serves the logarithm on all intervals inside a fixed one with positive endpoints. -/
theorem rate_log {J : RatioInterval} (hJ : Lt zero J.lower) {ε : FiniteRatio} (hε : Lt zero ε) :
    Exists (fun δ => And (Lt zero δ) (Exists (fun N => ∀ E (h : Lt zero E.lower),
      Inside E J → ∀ I n, Ordered I → Inside I E → Le I.width δ → Nat.le N n →
        Le (((log E h).map n).toFun I).width ε))) :=
  have hh := FiniteRatio.half_pos hε
  have hq := FiniteRatio.half_pos hh
  let R (E : RatioInterval) (h : Lt zero E.lower) :=
    StreamExtension.reciprocal (span E) (Logarithm.avoidsZero_span h)
  let G := R J hJ
  Exists.intro (ε.half.half.mul (G.bound.add one).inv)
    (And.intro (Integral.Extension.share_pos G.bound_nonneg hq)
      (Exists.intro (Nat.max (G.level (span J).lower (span J).upper ε.half.half)
          (FiniteRatio.dyadicLevel ε.half)) (fun E h i I n o iE w l =>
        let F := R E h
        have iS : Inside (span E) (span J) := Logarithm.span_inside
          (inside_trans i (Logarithm.inside_span J)) (Logarithm.one_inside_span J)
        have oE := Logarithm.ordered_span E
        have aE := Logarithm.avoidsZero_span h
        have aJ := Logarithm.avoidsZero_span hJ
        have small : Le F.bound G.bound := RatioInterval.magnitude_le_of_inside
          ((RatioInterval.ordered_inv_iff aE).mpr oE)
          ((RatioInterval.inside_inv_iff aE aJ).mpr iS)
        have near : Le I.width (ε.half.half.mul (F.bound.add one).inv) :=
          FiniteRatio.le_trans w (share_mono (FiniteRatio.le_of_lt hq) F.bound_nonneg small
            (FiniteRatio.le_refl _))
        have long : Le (span E).width (span J).width :=
          FiniteRatio.add_le_add iS.right (FiniteRatio.neg_le_neg iS.left)
        have len : Le zero (span E).width := FiniteRatio.sub_nonneg_iff.mpr oE
        let square (E : RatioInterval) := (Integral.gap (span E)).mul (Integral.gap (span E))
        have pJ : Lt zero (square J) :=
          FiniteRatio.mul_pos (Integral.gap_pos aJ) (Integral.gap_pos aJ)
        have pE : Lt zero (square E) :=
          FiniteRatio.mul_pos (Integral.gap_pos aE) (Integral.gap_pos aE)
        have squares : Le (square E).inv (square J).inv := FiniteRatio.inv_le_inv_of_pos pJ
          (FiniteRatio.mul_le_mul (gap_mono aJ oE iS) (gap_mono aJ oE iS)
            (FiniteRatio.le_of_lt (Integral.gap_pos aJ))
            (FiniteRatio.le_of_lt (Integral.gap_pos aE)))
        have part : Lt zero (ε.half.half.mul ((span J).width.add one).inv) :=
          Integral.Extension.share_pos (FiniteRatio.le_trans len long) hq
        have steps : Le (ε.half.half.mul ((span J).width.add one).inv |>.mul
              ((square J).inv.add one).inv)
            ((ε.half.half.mul ((span E).width.add one).inv).mul ((square E).inv.add one).inv) :=
          share_mono (FiniteRatio.le_of_lt part)
            (FiniteRatio.le_of_lt (FiniteRatio.inv_pos_iff.mpr pE)) squares
            (share_mono (FiniteRatio.le_of_lt hq) len long (FiniteRatio.le_refl _))
        have pos := Integral.Extension.share_pos
          (FiniteRatio.le_of_lt (FiniteRatio.inv_pos_iff.mpr pJ)) part
        have level : Nat.le (F.level (span E).lower (span E).upper ε.half.half)
            (G.level (span J).lower (span J).upper ε.half.half) :=
          Nat.max_le.mpr (And.intro
            (Nat.le_trans (FiniteRatio.ceilLog2_le_iff.mpr (FiniteRatio.le_trans
              (FiniteRatio.mul_le_mul long (FiniteRatio.inv_le_inv_of_pos pos steps)
                (FiniteRatio.le_of_lt (FiniteRatio.inv_pos_iff.mpr
                  (FiniteRatio.lt_of_lt_of_le pos steps))) (FiniteRatio.le_trans len long))
              (FiniteRatio.le_twoPow_ceilLog2 _))) (Nat.le_max_left _ _))
            (Nat.zero_le _))
        have first := F.accumulated_narrow (n := n) hh o
          (inside_trans iE (Logarithm.inside_span E)) near
          (Nat.le_trans level (Nat.le_trans (Nat.le_max_left _ _) l))
        have second : Le (offset E h n).width ε.half :=
          FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
            (RatioInterval.Sequence.modulus_dyadicLevel
              ((integral E h).neg.isDyadic_stream (Logarithm.one_inside_span E)).rate
              ε.half hh n (Nat.le_trans (Nat.le_max_right _ _) l))
        FiniteRatio.le_congr (FiniteRatio.equivalent_symm (RatioInterval.width_add _ _))
          (FiniteRatio.half_add_half ε) (FiniteRatio.add_le_add first second))))

/-- The logarithm as a further function for the standard library. Its derivative is `1 / x`. -/
def logarithmEntry : standard.Entry where
  test := isPositive
  extension E h := log E (isPositive_iff.mp h).left
  rule := .apply (Option.some StandardSymbol.reciprocal)
  test_inside o i := StandardSymbol.test_inside StandardSymbol.sqrt o i
  test_widen h := Exists.intro _ (isPositive_widen h)
  overlap h h' x i i' n := Logarithm.overlap_log (isPositive_iff.mp h).left
    (isPositive_iff.mp h').left (RatioInterval.ordered_point x) (RatioInterval.ordered_point x)
    i i' (And.intro (FiniteRatio.le_refl x) (FiniteRatio.le_refl x)) n n
  rate h _ hε := (rate_log (isPositive_iff.mp h).left hε).elim (fun δ hδ =>
    hδ.right.elim (fun N hN => Exists.intro δ (And.intro hδ.left
      (Exists.intro N (fun E h => hN E (isPositive_iff.mp h).left)))))
  rule_check _ h := avoidsZero_iff.mpr (Or.inl (isPositive_iff.mp h))
  primitive E h _ :=
    have p := isPositive_iff.mp h
    have a : Eq (StandardSymbol.test .reciprocal E) Bool.true := avoidsZero_iff.mpr (Or.inl p)
    Eq.subst (motive := fun A : StreamExtension E => A.Primitive (log E p.left).value E)
      (guarded_eq (StandardSymbol.extension .reciprocal E) a).symm
      (Logarithm.primitive_log p.left (avoidsZero_iff.mp a))

/-- The library with the reciprocal, the square root, the exponential function, the sine, the
cosine and the logarithm. -/
def standardWithLog : Library := standard.adjoin logarithmEntry

/-- The logarithm of an expression. -/
def logOf (e : Expression standardWithLog.Symbol) : Expression standardWithLog.Symbol :=
  .apply (Option.none (α := StandardSymbol)) e

/-- The reciprocal of an expression. -/
def inverseOf (e : Expression standardWithLog.Symbol) : Expression standardWithLog.Symbol :=
  .apply (Option.some StandardSymbol.reciprocal) e

/-- The symbolic derivative of `log e` is `1 / e` times the derivative of `e`. -/
theorem derivative_logOf (e : Expression standardWithLog.Symbol) :
    Eq (standardWithLog.derivative (logOf e))
      (.mul (inverseOf e) (standardWithLog.derivative e)) := rfl

/-- The check of `log e` on `D` passes at some level exactly when the check of `e` does and the
values of `e` at the rational points of `D` are all at least some `δ > 0`. -/
theorem exists_check_logOf_iff {D : RatioInterval} (o : Ordered D)
    {e : Expression standardWithLog.Symbol} :
    Iff (Exists (fun k => Eq (standardWithLog.check k D (logOf e)) Bool.true))
      (And (Exists (fun k => Eq (standardWithLog.check k D e) Bool.true))
        (Exists (fun δ => And (Lt zero δ) (∀ k, Eq (standardWithLog.check k D e) Bool.true →
          ∀ x, Inside (point x) D → ∀ n,
            Le δ ((standardWithLog.value k D e).value x n).upper)))) :=
  Library.exists_check_apply_iff_pos (L := standardWithLog) (Option.none (α := StandardSymbol))
    (fun _ => isPositive_iff) o

end Omega.Elementary
