/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.Recursive.Arithmetic
public import OmegaMath.Data.FiniteRatio.Comparison
public import OmegaMath.Data.FiniteRatio.Dyadic
public import OmegaMath.Arithmetic.RatioInterval.Basic

/-!
Omega original.

Exact ratios and rational intervals on codes. The code of a ratio is made from its numerator and
the predecessor of its denominator, and that of an interval from its two endpoints. All operations
return the given representatives, so the results hold as equalities of codes: the field
operations, halving, comparison, minimum, maximum and absolute value of ratios, and the sum,
negative, product and inverse of intervals are computable in every class closed under recursion,
in particular primitive recursive.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace Computability

open Omega Pairing
open Coding (nat int)

/-- The code of a ratio is the code of its numerator and of the predecessor of its denominator. -/
def Coding.ratio : Coding FiniteRatio :=
  (int.prod nat).retract (fun x => Prod.mk x.num x.denPred) (fun p => ⟨p.fst, p.snd⟩)
    (fun _ => rfl)

/-- The code of an interval is the code of its two endpoints. -/
def Coding.interval : Coding RatioInterval :=
  (Coding.ratio.prod Coding.ratio).retract (fun I => Prod.mk I.lower I.upper)
    (fun p => ⟨p.fst, p.snd⟩) (fun _ => rfl)

open Coding (ratio interval)

/-- Every natural number is the code of a ratio. -/
theorem Coding.bijective_ratio : Bijective ratio :=
  bijective_retract (bijective_prod bijective_int bijective_nat) (fun _ => rfl)

/-- Every natural number is the code of an interval. -/
theorem Coding.bijective_interval : Bijective interval :=
  bijective_retract (bijective_prod bijective_ratio bijective_ratio) (fun _ => rfl)

namespace RecursionClosed

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
variable {X : Type u} {Y : Type v} {c : Coding X} {d : Coding Y}
include h

/-! ### Ratios -/

/-- A ratio with computable numerator and denominator is computable. -/
theorem ratioMk {a : X → Int} {n : X → Nat} (ha : Computable C c int a)
    (hn : Computable C c nat n) :
    Computable C c ratio (fun x => FiniteRatio.mk (a x) (n x)) :=
  Computable.build (h.prodMk ha hn)

section

variable {f g : X → FiniteRatio} (hf : Computable C c ratio f) (hg : Computable C c ratio g)
include hf hg

omit hg in
/-- The numerator of a computable ratio is computable. -/
theorem num : Computable C c int (fun x => (f x).num) := h.fst (Computable.describe hf)

omit hg in
/-- The predecessor of the denominator of a computable ratio is computable. -/
theorem denPred : Computable C c nat (fun x => (f x).denPred) := h.snd (Computable.describe hf)

omit hg in
/-- The denominator of a computable ratio, as an integer, is computable. -/
theorem denominator : Computable C c int (fun x => IntRatio.denominator (f x).denPred) :=
  h.ofNat (h.natSucc (h.denPred hf))

/-- The product of the denominators is computable. -/
private theorem mulDenPred :
    Computable C c nat (fun x => IntRatio.mulDenPred (f x).denPred (g x).denPred) :=
  have a := h.denPred hf
  h.natAdd (h.natMul (h.natSucc a) (h.denPred hg)) a

/-- **Sums of computable ratios are computable.** -/
theorem ratioAdd : Computable C c ratio (fun x => (f x).add (g x)) :=
  h.ratioMk (h.intAdd (h.intMul (h.num hf) (h.denominator hg))
    (h.intMul (h.num hg) (h.denominator hf))) (h.mulDenPred hf hg)

/-- **Products of computable ratios are computable.** -/
theorem ratioMul : Computable C c ratio (fun x => (f x).mul (g x)) :=
  h.ratioMk (h.intMul (h.num hf) (h.num hg)) (h.mulDenPred hf hg)

omit hg in
/-- **Negatives of computable ratios are computable.** -/
theorem ratioNeg : Computable C c ratio (fun x => (f x).neg) :=
  h.ratioMk (h.intNeg (h.num hf)) (h.denPred hf)

/-- Differences of computable ratios are computable. -/
theorem ratioSub : Computable C c ratio (fun x => (f x).sub (g x)) :=
  h.ratioAdd hf (h.ratioNeg hg)

omit hg in
/-- **Inverses of computable ratios are computable**, with the value zero at zero. -/
theorem ratioInv : Computable C c ratio (fun x => (f x).inv) :=
  have den := h.denominator hf
  have i := h.identity (c.prod nat)
  have den' := h.compose den (h.fst i)
  have j := h.identity ((c.prod nat).prod nat)
  h.intCases
    (f := fun p => Nat.rec (motive := fun _ => FiniteRatio) FiniteRatio.zero
      (fun k _ => ⟨IntRatio.denominator (f p.fst).denPred, k⟩) p.snd)
    (g := fun p => ⟨(IntRatio.denominator (f p.fst).denPred).neg, p.snd⟩)
    (h.natCases (h.constant _ ratio FiniteRatio.zero)
      (h.ratioMk (h.compose den' (h.fst j)) (h.snd j)) (h.snd i))
    (h.ratioMk (h.intNeg den') (h.snd i)) (h.num hf)

omit hg in
/-- **Halves of computable ratios are computable.** -/
theorem ratioHalf : Computable C c ratio (fun x => (f x).half) :=
  h.ratioMul hf (h.constant c ratio ⟨Int.one, Nat.zero.succ⟩)

/-- **The comparison of two computable ratios is computable.** -/
theorem ratioBle : Computable C c Coding.bool (fun x => FiniteRatio.ble (f x) (g x)) :=
  h.bySign (h.constant c Coding.bool Bool.true) (h.constant c Coding.bool Bool.false)
    (h.num (h.ratioSub hg hf))

/-- **The lesser of two computable ratios is computable.** -/
theorem ratioMin : Computable C c ratio (fun x => FiniteRatio.min (f x) (g x)) :=
  h.bySign hf hg (h.num (h.ratioSub hg hf))

/-- **The greater of two computable ratios is computable.** -/
theorem ratioMax : Computable C c ratio (fun x => FiniteRatio.max (f x) (g x)) :=
  h.bySign hg hf (h.num (h.ratioSub hg hf))

omit hg in
/-- The absolute value of a computable ratio is computable. -/
theorem ratioAbs : Computable C c ratio (fun x => (f x).abs) := h.ratioMax hf (h.ratioNeg hf)

end

/-- The quotient of two computable natural numbers is computable. -/
theorem natDiv {m n : X → Nat} (hm : Computable C c nat m) (hn : Computable C c nat n) :
    Computable C c ratio (fun x => FiniteRatio.natDiv (m x) (n x)) :=
  h.ratioMk (h.ofNat hm) (h.natPred hn)

/-- The ratio `1 / 2^n` of a computable natural number `n` is computable. -/
theorem dyadic {n : X → Nat} (hn : Computable C c nat n) :
    Computable C c ratio (fun x => FiniteRatio.dyadic (n x)) :=
  h.natDiv (h.constant c nat Nat.one) (h.natPow (h.constant c nat Nat.one.succ) hn)

/-- The ratio `2^n` of a computable natural number `n` is computable. -/
theorem twoPow {n : X → Nat} (hn : Computable C c nat n) :
    Computable C c ratio (fun x => FiniteRatio.twoPow (n x)) :=
  h.natDiv (h.natPow (h.constant c nat Nat.one.succ) hn) (h.constant c nat Nat.one)

/-- The least exponent of a power of two that reaches a computable ratio is computable. -/
theorem leastExponent {f : X → FiniteRatio} (hf : Computable C c ratio f) :
    Computable C c nat (fun x => FiniteRatio.leastExponent (f x)) :=
  have i := h.identity (c.prod (nat.prod nat))
  have s := h.snd (h.snd i)
  h.natRec (s := fun p => Int.rec (motive := fun _ => Nat) (fun _ => p.snd.snd)
      (fun _ => p.snd.fst.succ) ((FiniteRatio.twoPow p.snd.snd).sub (f p.fst)).num)
    (h.constant c nat Nat.zero)
    (h.bySign s (h.natSucc (h.fst (h.snd i)))
      (h.num (h.ratioSub (h.twoPow s) (h.compose hf (h.fst i)))))
    (h.natAbs (h.num hf))

/-! ### Intervals -/

/-- An interval with computable endpoints is computable. -/
theorem intervalMk {f g : X → FiniteRatio} (hf : Computable C c ratio f)
    (hg : Computable C c ratio g) :
    Computable C c interval (fun x => RatioInterval.mk (f x) (g x)) :=
  Computable.build (h.prodMk hf hg)

section

variable {I J : X → RatioInterval} (hI : Computable C c interval I)
  (hJ : Computable C c interval J)
include hI hJ

omit hJ in
/-- The lower endpoint of a computable interval is computable. -/
theorem lower : Computable C c ratio (fun x => (I x).lower) := h.fst (Computable.describe hI)

omit hJ in
/-- The upper endpoint of a computable interval is computable. -/
theorem upper : Computable C c ratio (fun x => (I x).upper) := h.snd (Computable.describe hI)

/-- **Sums of computable intervals are computable.** -/
theorem intervalAdd : Computable C c interval (fun x => (I x).add (J x)) :=
  h.intervalMk (h.ratioAdd (h.lower hI) (h.lower hJ)) (h.ratioAdd (h.upper hI) (h.upper hJ))

omit hJ in
/-- **Negatives of computable intervals are computable.** -/
theorem intervalNeg : Computable C c interval (fun x => (I x).neg) :=
  h.intervalMk (h.ratioNeg (h.upper hI)) (h.ratioNeg (h.lower hI))

/-- **Products of computable intervals are computable.** -/
theorem intervalMul : Computable C c interval (fun x => (I x).mul (J x)) :=
  have ll := h.ratioMul (h.lower hI) (h.lower hJ)
  have lu := h.ratioMul (h.lower hI) (h.upper hJ)
  have ul := h.ratioMul (h.upper hI) (h.lower hJ)
  have uu := h.ratioMul (h.upper hI) (h.upper hJ)
  h.intervalMk (h.ratioMin (h.ratioMin ll lu) (h.ratioMin ul uu))
    (h.ratioMax (h.ratioMax ll lu) (h.ratioMax ul uu))

omit hJ in
/-- **Inverses of computable intervals are computable.** -/
theorem intervalInv : Computable C c interval (fun x => (I x).inv) :=
  h.intervalMk (h.ratioInv (h.upper hI)) (h.ratioInv (h.lower hI))

omit hJ in
/-- The width of a computable interval is computable. -/
theorem width : Computable C c ratio (fun x => (I x).width) := h.ratioSub (h.upper hI) (h.lower hI)

omit hJ in
/-- The magnitude of a computable interval is computable. -/
theorem magnitude : Computable C c ratio (fun x => (I x).magnitude) :=
  h.ratioMax (h.ratioAbs (h.lower hI)) (h.ratioAbs (h.upper hI))

end

/-- The interval of a single computable ratio is computable. -/
theorem point {f : X → FiniteRatio} (hf : Computable C c ratio f) :
    Computable C c interval (fun x => RatioInterval.point (f x)) := h.intervalMk hf hf

end RecursionClosed

/-! ### The operations as functions of their arguments -/

/-- **Exact arithmetic is primitive recursive.** Addition, multiplication, comparison, minimum and
maximum of ratios as functions of a pair, and the negative, the inverse and the half of a ratio,
are primitive recursive on codes. -/
theorem primitiveRecursive_ratio :
    And (And (Computable PrimitiveRecursive (ratio.prod ratio) ratio (fun p => p.fst.add p.snd))
        (Computable PrimitiveRecursive (ratio.prod ratio) ratio (fun p => p.fst.mul p.snd)))
      (And (And (Computable PrimitiveRecursive ratio ratio FiniteRatio.neg)
          (And (Computable PrimitiveRecursive ratio ratio FiniteRatio.inv)
            (Computable PrimitiveRecursive ratio ratio FiniteRatio.half)))
        (And (Computable PrimitiveRecursive (ratio.prod ratio) Coding.bool
            (fun p => FiniteRatio.ble p.fst p.snd))
          (And (Computable PrimitiveRecursive (ratio.prod ratio) ratio
              (fun p => FiniteRatio.min p.fst p.snd))
            (Computable PrimitiveRecursive (ratio.prod ratio) ratio
              (fun p => FiniteRatio.max p.fst p.snd))))) :=
  have h := primitiveRecursive_closed
  have i := h.identity ratio
  have p := h.identity (ratio.prod ratio)
  have a := h.fst p
  have b := h.snd p
  And.intro (And.intro (h.ratioAdd a b) (h.ratioMul a b)) (And.intro
    (And.intro (h.ratioNeg i) (And.intro (h.ratioInv i) (h.ratioHalf i)))
    (And.intro (h.ratioBle a b) (And.intro (h.ratioMin a b) (h.ratioMax a b))))

/-- **Interval arithmetic is primitive recursive.** Addition and multiplication of intervals as
functions of a pair, and the negative and the inverse of an interval, are primitive recursive on
codes. -/
theorem primitiveRecursive_interval :
    And (And (Computable PrimitiveRecursive (interval.prod interval) interval
          (fun p => p.fst.add p.snd))
        (Computable PrimitiveRecursive (interval.prod interval) interval
          (fun p => p.fst.mul p.snd)))
      (And (Computable PrimitiveRecursive interval interval RatioInterval.neg)
        (Computable PrimitiveRecursive interval interval RatioInterval.inv)) :=
  have h := primitiveRecursive_closed
  have i := h.identity interval
  have p := h.identity (interval.prod interval)
  And.intro (And.intro (h.intervalAdd (h.fst p) (h.snd p)) (h.intervalMul (h.fst p) (h.snd p)))
    (And.intro (h.intervalNeg i) (h.intervalInv i))

end Computability

end Omega
