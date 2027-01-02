/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Arctangent.Integral
public import OmegaMath.Calculus.Functions.Elementary.Logarithm

/-!
Omega original.

The function `1 / (1 + x²)` and the arctangent as further functions for expressions. Both are
defined on every interval. The derivative of the first one is a polynomial in `x` and the function
itself, and the derivative of the arctangent is the first function. On an interval `E` both are read
from the least interval `[-2 ^ j, 2 ^ j]` that contains `E`, so that finitely many rates serve all
intervals inside a fixed one.
-/

noncomputable section

@[expose] public section

namespace Omega.Elementary

open Omega.Polynomial (Variables prove e0 e1 e2)
open FiniteRatio (Le Lt Equivalent zero one twoPow ceilLog2)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Ordered Overlap point widen magnitude inside_trans inside_refl)
open Integral (StreamExtension)
open Integral.StreamExtension (constant identity)
open Arctangent (arctan slope denominator onePlus)

/-! ### Functions read from dyadic balls -/

/-- The interval `[-2 ^ j, 2 ^ j]`. -/
def dyadicBall (j : Nat) : RatioInterval := ⟨(twoPow j).neg, twoPow j⟩

/-- The exponent of the least dyadic ball that contains `E`. -/
def ballLevel (E : RatioInterval) : Nat := ceilLog2 (magnitude E)

/-- An interval lies inside its dyadic ball. -/
theorem inside_dyadicBall {E : RatioInterval} {j : Nat} (h : Nat.le (ballLevel E) j) :
    Inside E (dyadicBall j) :=
  have l : Le (magnitude E) (twoPow j) := FiniteRatio.ceilLog2_le_iff.mp h
  And.intro
    (FiniteRatio.le_congr (equivalent_refl _) (FiniteRatio.neg_neg _) (FiniteRatio.neg_le_neg
      (FiniteRatio.le_trans (FiniteRatio.neg_le_abs _)
        (FiniteRatio.le_trans (FiniteRatio.le_max_left _ _) l))))
    (FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
      (FiniteRatio.le_trans (FiniteRatio.le_max_right _ _) l))

/-- A family of functions on the dyadic balls gives a function on every interval. -/
def onBall (f : ∀ E : RatioInterval, StreamExtension E) (E : RatioInterval) : StreamExtension E :=
  (f (dyadicBall (ballLevel E))).restrict (inside_dyadicBall (Nat.le_refl _))

/-- The values of a function read from dyadic balls are its values on the dyadic ball. -/
theorem hasValue_onBall (f : ∀ E : RatioInterval, StreamExtension E) {E : RatioInterval}
    {x c : FiniteRatio} (h : (f (dyadicBall (ballLevel E))).HasValue x c) :
    (onBall f E).HasValue x c := h

/-- One rate serves a function read from dyadic balls on all intervals inside a fixed one. -/
theorem rate_onBall (f : ∀ E : RatioInterval, StreamExtension E) (J : RatioInterval)
    {ε : FiniteRatio} (hε : Lt zero ε) :
    Exists (fun δ => And (Lt zero δ) (Exists (fun N => ∀ E, Inside E J → ∀ I n, Ordered I →
      Inside I E → Le I.width δ → Nat.le N n → Le (((onBall f E).map n).toFun I).width ε))) :=
  (common_rate (fun j δ N => ∀ I n, Ordered I → Inside I (dyadicBall j) → Le I.width δ →
      Nat.le N n → Le (((f (dyadicBall j)).map n).toFun I).width ε)
    (fun _ _ _ _ _ l g p I n o m w r => p I n o m (FiniteRatio.le_trans w l) (Nat.le_trans g r))
    (fun j => Exists.intro ((f (dyadicBall j)).precision ε) (And.intro
      ((f (dyadicBall j)).precision_pos ε hε) (Exists.intro ((f (dyadicBall j)).stage ε)
        (fun I n o i w r => (f (dyadicBall j)).narrow ε I n hε o i w r))))
    (ballLevel J)).elim (fun δ hδ => hδ.right.elim (fun N hN =>
      Exists.intro δ (And.intro hδ.left (Exists.intro N (fun E i I n o iE w l =>
        have small : Nat.le (ballLevel E) (ballLevel J) :=
          FiniteRatio.ceilLog2_le_iff.mpr (FiniteRatio.le_trans
            (RatioInterval.magnitude_le_of_inside (StreamExtension.domain_ordered o iE) i)
            (FiniteRatio.le_twoPow_ceilLog2 _))
        hN _ small I n o (inside_trans iE (inside_dyadicBall (Nat.le_refl _))) w l)))))

/-! ### The function `1 / (1 + x²)` and the arctangent -/

variable {E E' : RatioInterval}

/-- The function read from dyadic balls has the value `1 / (1 + x²)` at a rational number `x`. -/
theorem hasValue_onBall_slope {x : FiniteRatio} (h : Inside (point x) E) :
    (onBall slope E).HasValue x (onePlus x).inv :=
  hasValue_onBall slope
    (Arctangent.hasValue_slope (inside_trans h (inside_dyadicBall (Nat.le_refl (ballLevel E)))))

/-- The derivative of `1 / (1 + x²)` is `-2x (1 / (1 + x²))²`. -/
theorem primitive_onBall_slope (E : RatioInterval) :
    (((identity E).add (identity E)).mul ((onBall slope E).mul (onBall slope E))).neg.Primitive
      (onBall slope E).value E :=
  let B := dyadicBall (ballLevel E)
  have i : Inside E B := inside_dyadicBall (Nat.le_refl _)
  have whole : (((slope B).mul (slope B)).neg.mul ((identity B).add (identity B))).Primitive
      (slope B).value B :=
    (Arctangent.primitive_denominator B).reciprocalOf (inside_refl B)
      (Arctangent.ordered_denominatorRange B) (Arctangent.avoidsZero_denominatorRange B)
      (Arctangent.staysIn_denominatorRange B)
  have part : (((slope B).mul (slope B)).neg.mul ((identity B).add (identity B))).Primitive
      (onBall slope E).value E := whole.restrict i
  have var {D : RatioInterval} (x : FiniteRatio) : ((identity D).add (identity D)).HasValue x
      (x.add x) := (StreamExtension.hasValue_identity x).add (StreamExtension.hasValue_identity x)
  part.of_agree i (inside_refl E) (fun _ hx => (onBall slope E).convergent_value hx)
    (StreamExtension.agree_of_hasValue
      (fun x hx =>
        have h := Arctangent.hasValue_slope (inside_trans hx i)
        (h.mul h).neg.mul (var x))
      (fun x hx => ((var x).mul ((hasValue_onBall_slope hx).mul (hasValue_onBall_slope hx))).neg)
      (fun x _ => prove rationalRing rationalRingLaws
        (.cons x (.cons (onePlus x).inv (.nil rationalRing)))
        ((e1.mul e1).neg.mul (e0.add e0)) ((e0.add e0).mul (e1.mul e1)).neg rfl)
      i (inside_refl E))

/-- The derivative of the arctangent is `1 / (1 + x²)`. -/
theorem primitive_onBall_arctan (E : RatioInterval) :
    (onBall slope E).Primitive (onBall arctan E).value E :=
  let B := dyadicBall (ballLevel E)
  have i : Inside E B := inside_dyadicBall (Nat.le_refl _)
  have part : (slope B).Primitive (onBall arctan E).value E :=
    (Arctangent.primitive_arctan B).restrict i
  part.of_agree i (inside_refl E) (fun _ hx => (onBall arctan E).convergent_value hx)
    (StreamExtension.agree_of_hasValue
      (fun _ hx => Arctangent.hasValue_slope (inside_trans hx i))
      (fun _ hx => hasValue_onBall_slope hx) (fun _ _ => equivalent_refl _) i (inside_refl E))

/-- The point interval of a rational number overlaps itself. -/
theorem self_point (x : FiniteRatio) : Overlap (point x) (point x) :=
  And.intro (FiniteRatio.le_refl x) (FiniteRatio.le_refl x)

/-- The function read from dyadic balls has the values of the arctangent on every domain. -/
theorem overlap_onBall_arctan (D : RatioInterval) {x : FiniteRatio} (h : Inside (point x) E)
    (k : Inside (point x) D) :
    RatioInterval.Sequence.Overlap ((onBall arctan E).value x) ((arctan D).value x) := fun n =>
  Arctangent.overlap_arctan _ _ (RatioInterval.ordered_point x) (RatioInterval.ordered_point x)
    (inside_trans h (inside_dyadicBall (Nat.le_refl _))) k (self_point x) n n

/-! ### The entries -/

/-- The function `1 / (1 + x²)` as a further function for a library. Its derivative is
`-(x + x) (1 / (1 + x²))²`. -/
def arctangentDerivativeEntry (L : Library) : L.Entry where
  test _ := Bool.true
  extension E _ := onBall slope E
  rule := .neg (.mul (.add .var .var) (.mul (.apply Option.none) (.apply Option.none)))
  test_inside _ _ _ := rfl
  test_widen _ := Exists.intro one (And.intro FiniteRatio.zero_lt_one rfl)
  overlap _ _ _ i i' := RatioInterval.Sequence.overlap_trans_of_convergent
    ((onBall slope _).nested_value i) (RatioInterval.Sequence.convergent_const _)
    ((onBall slope _).nested_value i') (hasValue_onBall_slope i)
    (RatioInterval.Sequence.overlap_symm (hasValue_onBall_slope i'))
  rate {J} _ {_} hε := (rate_onBall slope J hε).elim (fun δ hδ => hδ.right.elim (fun N hN =>
    Exists.intro δ (And.intro hδ.left (Exists.intro N (fun E _ => hN E)))))
  rule_check _ _ := rfl
  primitive E _ _ := primitive_onBall_slope E

/-- The arctangent as a further function for a library that contains `1 / (1 + x²)`, which is its
derivative. -/
def arctangentEntry (L : Library) : (L.adjoin (arctangentDerivativeEntry L)).Entry where
  test _ := Bool.true
  extension E _ := onBall arctan E
  rule := .apply (Option.some Option.none)
  test_inside _ _ _ := rfl
  test_widen _ := Exists.intro one (And.intro FiniteRatio.zero_lt_one rfl)
  overlap {_ E'} _ _ _ i i' := fun n => Arctangent.overlap_arctan _ _
    (RatioInterval.ordered_point _) (RatioInterval.ordered_point _)
    (inside_trans i (inside_dyadicBall (Nat.le_refl _)))
    (inside_trans i' (inside_dyadicBall (Nat.le_refl (ballLevel E')))) (self_point _) n n
  rate {J} _ {_} hε := (rate_onBall arctan J hε).elim (fun δ hδ => hδ.right.elim (fun N hN =>
    Exists.intro δ (And.intro hδ.left (Exists.intro N (fun E _ => hN E)))))
  rule_check _ _ := rfl
  primitive E _ _ := primitive_onBall_arctan E

/-- The library `L` with the functions `1 / (1 + x²)` and arctangent. -/
def Library.withArctangent (L : Library) : Library :=
  (L.adjoin (arctangentDerivativeEntry L)).adjoin (arctangentEntry L)

/-- The library with the reciprocal, the square root, the exponential function, the sine, the
cosine, the logarithm, the function `1 / (1 + x²)` and the arctangent. -/
def standardWithArctangent : Library := standardWithLog.withArctangent

section

variable {L : Library} {D : RatioInterval}

/-- The arctangent of an expression. -/
def arctanOf (e : Expression L.withArctangent.Symbol) : Expression L.withArctangent.Symbol :=
  .apply (Option.none (α := Option L.Symbol)) e

/-- The function `1 / (1 + x²)` of an expression. -/
def arctangentDerivativeOf (e : Expression L.withArctangent.Symbol) :
    Expression L.withArctangent.Symbol :=
  .apply (Option.some (Option.none (α := L.Symbol))) e

/-- The symbolic derivative of `arctan e` is `1 / (1 + e²)` times the derivative of `e`. -/
theorem derivative_arctanOf (e : Expression L.withArctangent.Symbol) :
    Eq (L.withArctangent.derivative (arctanOf e))
      (.mul (arctangentDerivativeOf e) (L.withArctangent.derivative e)) := rfl

/-- The check of `arctan e` on `D` is the check of `e`: the arctangent asks for nothing. -/
theorem check_arctanOf (k : Nat) (e : Expression L.withArctangent.Symbol) :
    Iff (Eq (L.withArctangent.check k D (arctanOf e)) Bool.true)
      (Eq (L.withArctangent.check k D e) Bool.true) :=
  Iff.intro (fun h => (Bool.and_parts h).left) (fun h => Bool.and_join h rfl)

end

end Omega.Elementary
