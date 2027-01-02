/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Calculus.Functions.Elementary.RootDerivative
public import OmegaMath.Calculus.Integral.Polynomial
public import OmegaMath.Computability.EffectiveFunction.Operations
public import OmegaMath.Computability.IntervalMachine.EffectiveRoots

/-!
Omega original.

Polynomials, the function `1 / x` on intervals that avoid zero and the square root on intervals of
nonnegative numbers are effective. One program serves all polynomials and all rational domains. The
function `1 / √x` and, for an effective `F` with values in a given interval `E`, the functions
`1 / F` and `√F` are effective as compositions. Values of `F` outside `E` are first moved into `E`.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open Computability
open Coding (nat ratio interval)
open FiniteRatio (zero one Le Lt)
open RatioInterval (Ordered AvoidsZero)

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
variable {X : Type u} {c : Coding X}
include h

namespace EffectiveFamily

/-! ### Functions with a constant factor as their rate -/

/-- Interval maps with a factor for the widths: if the map and the factor are computable, the stream
extensions whose map does not depend on the level form an effective family. -/
theorem ofFactor {D : X → RatioInterval} (hD : Computable C c interval D)
    {F : ∀ x, IntervalMap (D x)}
    (hF : Computable C (c.prod interval) interval (fun q => (F q.fst).toFun q.snd))
    {M : X → FiniteRatio} (hM : Computable C c ratio M) (p : ∀ x, Le zero (M x))
    (w : ∀ x I, Ordered I → RatioInterval.Inside I (D x) →
      Le ((F x).toFun I).width ((M x).mul I.width)) :
    EffectiveFamily C c
      (fun x => StreamExtension.ofExtension (Extension.ofFactor (F x) (M x) (p x) (w x))) :=
  have i := h.identity (c.prod (nat.prod interval))
  have j := h.identity (c.prod ratio)
  ⟨hD, h.compose hF (h.prodMk (h.fst i) (h.snd (h.snd i))),
    computable_share h (h.compose hM (h.fst j)) (h.snd j),
    h.constant (c.prod ratio) nat Nat.zero⟩

/-- **Polynomials are effective**, as a function of the list of coefficients and the domain. -/
theorem polynomial {D : X → RatioInterval} (hD : Computable C c interval D)
    {p : X → List FiniteRatio} (hp : Computable C c ratio.list p) :
    EffectiveFamily C c
      (fun x => StreamExtension.ofExtension (polynomialExtension (p x) (D x))) :=
  have i := h.identity (c.prod interval)
  ofFactor h hD (F := fun x => polynomialMap (p x) (D x))
    (IntervalMachine.computable_horner h (h.compose hp (h.fst i)) (h.snd i))
    (IntervalMachine.computable_slopeBound h hp hD) (fun x =>
      RatioPolynomial.slopeBound_nonneg (p x) (D x))
    (fun x => width_horner_le_slopeBound (p x) (D x))

/-! ### The reciprocal -/

/-- **The function `1 / x` is effective**, as a function of its domain, a rational interval that
avoids zero. -/
theorem reciprocal {D : X → RatioInterval} (hD : Computable C c interval D)
    (a : ∀ x, AvoidsZero (D x)) :
    EffectiveFamily C c (fun x => StreamExtension.reciprocal (D x) (a x)) :=
  have g := h.ratioMin (h.ratioAbs (h.lower hD)) (h.ratioAbs (h.upper hD))
  have factor : Computable C c ratio (fun x => ((gap (D x)).mul (gap (D x))).inv) :=
    h.ratioInv (h.ratioMul g g)
  have i := h.identity (c.prod (nat.prod interval))
  have j := h.identity (c.prod ratio)
  have factor' := h.compose factor (h.fst j)
  ⟨hD, h.intervalInv (h.snd (h.snd i)), computable_share h factor' (h.snd j),
    h.constant (c.prod ratio) nat Nat.zero⟩

/-- The functions `1 / F`, where the values of `F` are first moved into the interval `E`, are
effective if the functions `F` are. Where the values of `F` lie in `E`, this is the reciprocal of
`F` (`StreamExtension.mul_reciprocalOf`). -/
theorem reciprocalOf {D : X → RatioInterval} {F : ∀ x, StreamExtension (D x)}
    (hF : EffectiveFamily C c F) {E : X → RatioInterval} (hE : Computable C c interval E)
    (o : ∀ x, Ordered (E x)) (a : ∀ x, AvoidsZero (E x)) :
    EffectiveFamily C c (fun x => (F x).reciprocalOf (E x) (o x) (a x)) :=
  (reciprocal h hE a).compose h hF (fun x _ => o x)

end EffectiveFamily

end Omega.Integral

namespace Omega.SquareRoot

open Computability
open Coding (nat ratio interval)
open FiniteRatio (zero one Le Lt)
open Integral (EffectiveFamily StreamExtension)

section

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
variable {X : Type u} {c : Coding X}
include h

/-! ### The square root -/

/-- The steps of the digits are computable. -/
theorem computable_step {s k : X → Nat} (hs : Computable C c nat s) (hk : Computable C c nat k) :
    Computable C c ratio (fun x => step (s x) (k x)) :=
  have i := h.identity (c.prod (nat.prod ratio))
  (h.natRec (s := fun q => q.snd.snd.half) (h.twoPow hs) (h.ratioHalf (h.snd (h.snd i)))
    hk).congr (fun _ => rfl)

/-- The approximations of the square root from below are computable. -/
theorem computable_floor {s k : X → Nat} {t : X → FiniteRatio} (hs : Computable C c nat s)
    (ht : Computable C c ratio t) (hk : Computable C c nat k) :
    Computable C c ratio (fun x => floor (s x) (t x) (k x)) :=
  have i := h.identity (c.prod (nat.prod ratio))
  have a := h.snd (h.snd i)
  have b := h.ratioAdd a (computable_step h (h.compose hs (h.fst i))
    (h.natSucc (h.fst (h.snd i))))
  h.natRec (s := fun q => next (t q.fst) q.snd.snd (step (s q.fst) q.snd.fst.succ))
    (h.constant c ratio zero)
    (h.bySign b a (h.num (h.ratioSub (h.compose ht (h.fst i)) (h.ratioMul b b)))) hk

/-- **The square root is effective**, as a function of its domain, a rational interval of
nonnegative numbers. -/
theorem effectiveFamily_sqrt {D : X → RatioInterval} (hD : Computable C c interval D)
    (p : ∀ x, Le zero (D x).lower) : EffectiveFamily C c (fun x => sqrt (D x) (p x)) :=
  have i := h.identity (c.prod (nat.prod interval))
  have j := h.identity (c.prod ratio)
  have s : Computable C c nat (fun x => FiniteRatio.ceilLog2 (D x).upper) :=
    h.ceilLog2 (h.upper hD)
  have s' := h.compose s (h.fst i)
  have k := h.fst (h.snd i)
  have s'' := h.compose s (h.fst j)
  have ε := h.ratioHalf (h.snd j)
  ⟨hD, h.intervalMk (computable_floor h s' (h.lower (h.snd (h.snd i))) k)
      (h.ratioAdd (computable_floor h s' (h.upper (h.snd (h.snd i))) k) (computable_step h s' k)),
    h.ratioMul ε ε, h.ceilLog2 (h.ratioMul (h.twoPow s'')
      (h.ratioInv (h.ratioHalf ε)))⟩

/-- The functions `1 / √x` on intervals of positive numbers are effective. -/
theorem effectiveFamily_inverseRoot {D : X → RatioInterval} (hD : Computable C c interval D)
    (p : ∀ x, Lt zero (D x).lower) : EffectiveFamily C c (fun x => inverseRoot (D x) (p x)) :=
  have one' := h.constant c ratio one
  (effectiveFamily_sqrt h hD (fun x => FiniteRatio.le_of_lt (p x))).reciprocalOf h
    (E := fun x => rootRange (D x))
    (h.intervalMk (h.ratioMin one' (h.lower hD)) (h.ratioMax one' (h.upper hD)))
    (fun x => ordered_rootRange (D x)) _

end

end Omega.SquareRoot

namespace Omega.Integral

open Computability
open Coding (nat ratio interval)
open FiniteRatio (zero one Le Lt)
open RatioInterval (Ordered AvoidsZero)

section

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
include h

/-- The functions `√F`, where the values of `F` are first moved into the interval `E`, are effective
if the functions `F` are. Where the values of `F` lie in `E`, this is the square root of `F`
(`StreamExtension.sqrtOf_mul_self`). -/
theorem EffectiveFamily.sqrtOf {X : Type u} {c : Coding X} {D : X → RatioInterval}
    {F : ∀ x, StreamExtension (D x)} (hF : EffectiveFamily C c F) {E : X → RatioInterval}
    (hE : Computable C c interval E) (o : ∀ x, Ordered (E x)) (p : ∀ x, Le zero (E x).lower) :
    EffectiveFamily C c (fun x => (F x).sqrtOf (E x) (o x) (p x)) :=
  (SquareRoot.effectiveFamily_sqrt h hE p).compose h hF (fun x _ => o x)

/-! ### Single functions -/

namespace StreamExtension

/-- **Polynomials are effective** on every rational interval. -/
theorem effective_polynomial (p : List FiniteRatio) (D : RatioInterval) :
    (ofExtension (polynomialExtension p D)).Effective C :=
  .of_family h (.polynomial h (h.constant nat interval D) (h.constant nat ratio.list p))

/-- **The function `1 / x` is effective** on every rational interval that avoids zero, in particular
on every interval of positive numbers. -/
theorem effective_reciprocal (D : RatioInterval) (a : AvoidsZero D) :
    (reciprocal D a).Effective C :=
  .of_family h (.reciprocal h (h.constant nat interval D) (fun _ => a))

/-- **The square root is effective** on every rational interval of nonnegative numbers. -/
theorem effective_sqrt (D : RatioInterval) (p : Le zero D.lower) :
    (SquareRoot.sqrt D p).Effective C :=
  .of_family h (SquareRoot.effectiveFamily_sqrt h (h.constant nat interval D) (fun _ => p))

/-- The function `1 / √x` is effective on every rational interval of positive numbers. -/
theorem effective_inverseRoot (D : RatioInterval) (p : Lt zero D.lower) :
    (SquareRoot.inverseRoot D p).Effective C :=
  .of_family h (SquareRoot.effectiveFamily_inverseRoot h (h.constant nat interval D)
    (fun _ => p))

variable {D E : RatioInterval} {F : StreamExtension D} (hF : F.Effective C)
include hF

/-- The function `1 / F`, where the values of `F` are first moved into the interval `E`, is
effective if `F` is. Where the values of `F` lie in `E`, this is the reciprocal of `F`
(`mul_reciprocalOf`). -/
theorem Effective.reciprocalOf (o : Ordered E) (a : AvoidsZero E) :
    (F.reciprocalOf E o a).Effective C := hF.compose h (effective_reciprocal h E a) (fun _ => o)

/-- The function `√F`, where the values of `F` are first moved into the interval `E`, is effective
if `F` is. Where the values of `F` lie in `E`, this is the square root of `F` (`sqrtOf_mul_self`).
-/
theorem Effective.sqrtOf (o : Ordered E) (p : Le zero E.lower) :
    (F.sqrtOf E o p).Effective C := hF.compose h (effective_sqrt h E p) (fun _ => o)

end StreamExtension

end

end Omega.Integral
