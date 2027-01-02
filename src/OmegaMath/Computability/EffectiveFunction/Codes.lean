/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.Recursive.Ratio
public import OmegaMath.Data.FiniteRatio.CeilLog
public import OmegaMath.Arithmetic.RatioInterval.FiniteSum
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Dyadic
public import OmegaMath.Calculus.PolynomialError.Bound

/-!
Omega original.

Further functions on codes, for every class of functions closed under recursion: truth values,
binary logarithms of ratios, powers and multiples of ratios, sampling levels, finite sums of
intervals, and recursions in which the parameter moves forward by one in every step.
-/

noncomputable section

@[expose] public section

namespace Omega.Computability

open Coding (nat ratio interval)
open RatioPolynomial (ratios)

namespace RecursionClosed

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
variable {X : Type u} {Y : Type v} {c : Coding X} {d : Coding Y}
include h

/-! ### Truth values -/

section

variable {a b : X → Bool} (ha : Computable C c Coding.bool a) (hb : Computable C c Coding.bool b)
include ha hb

/-- The conjunction of two computable truth values is computable. -/
theorem boolAnd : Computable C c Coding.bool (fun x => Bool.and (a x) (b x)) :=
  (h.boolCases (h.constant c Coding.bool Bool.false) hb ha).congr (fun x =>
    Bool.rec (motive := fun t => Eq (Bool.rec (motive := fun _ => Bool) Bool.false (b x) t)
      (Bool.and t (b x))) rfl rfl (a x))

/-- The disjunction of two computable truth values is computable. -/
theorem boolOr : Computable C c Coding.bool (fun x => Bool.or (a x) (b x)) :=
  (h.boolCases hb (h.constant c Coding.bool Bool.true) ha).congr (fun x =>
    Bool.rec (motive := fun t => Eq (Bool.rec (motive := fun _ => Bool) (b x) Bool.true t)
      (Bool.or t (b x))) rfl rfl (a x))

omit hb in
/-- The negation of a computable truth value is computable. -/
theorem boolNot : Computable C c Coding.bool (fun x => Bool.not (a x)) :=
  (h.boolCases (h.constant c Coding.bool Bool.true) (h.constant c Coding.bool Bool.false)
    ha).congr (fun x =>
    Bool.rec (motive := fun t => Eq (Bool.rec (motive := fun _ => Bool) Bool.true Bool.false t)
      (Bool.not t)) rfl rfl (a x))

end

/-! ### Ratios -/

section

variable {f : X → FiniteRatio} (hf : Computable C c ratio f)
include hf

/-- The binary logarithm of a computable ratio, rounded up, is computable. -/
theorem ceilLog2 : Computable C c nat (fun x => FiniteRatio.ceilLog2 (f x)) :=
  (h.leastExponent hf).congr (fun x => (FiniteRatio.ceilLog2_eq_leastExponent (f x)).symm)

/-- The least `n` with `2 ^ -n ≤ ε` is computable from a computable ratio `ε`. -/
theorem dyadicLevel : Computable C c nat (fun x => FiniteRatio.dyadicLevel (f x)) :=
  h.ceilLog2 (h.ratioInv hf)

/-- Powers of a computable ratio are computable. -/
theorem ratioPow {n : X → Nat} (hn : Computable C c nat n) :
    Computable C c ratio (fun x => ratios.pow (f x) (n x)) :=
  have i := h.identity (c.prod (nat.prod ratio))
  h.natRec (s := fun q => (f q.fst).mul q.snd.snd) (h.constant c ratio FiniteRatio.one)
    (h.ratioMul (h.compose hf (h.fst i)) (h.snd (h.snd i))) hn

/-- Natural multiples of a computable ratio are computable. -/
theorem nsmul {n : X → Nat} (hn : Computable C c nat n) :
    Computable C c ratio (fun x => ratios.nsmul (n x) (f x)) :=
  have i := h.identity (c.prod (nat.prod ratio))
  (h.natRec (s := fun q => q.snd.snd.add (f q.fst)) (h.constant c ratio FiniteRatio.zero)
    (h.ratioAdd (h.snd (h.snd i)) (h.compose hf (h.fst i))) hn).congr (fun _ => rfl)

end

/-- The reading steps obtained from a computable modulus, which may depend on a parameter, are
computable. -/
theorem sampleLevel {μ : X → FiniteRatio → Nat}
    (hμ : Computable C (c.prod ratio) nat (fun q => μ q.fst q.snd)) {n : X → Nat}
    (hn : Computable C c nat n) :
    Computable C c nat (fun x => RatioInterval.Sequence.sampleLevel (μ x) (n x)) :=
  have i := h.identity (c.prod (nat.prod nat))
  have j := h.natSucc (h.fst (h.snd i))
  h.natRec (s := fun q => Nat.max q.snd.snd
      (Nat.max q.snd.fst.succ (μ q.fst (FiniteRatio.dyadic q.snd.fst.succ))))
    (h.compose hμ (h.prodMk (h.identity c) (h.dyadic (h.constant c nat Nat.zero))))
    (h.natMax (h.snd (h.snd i))
      (h.natMax j (h.compose hμ (h.prodMk (h.fst i) (h.dyadic j))))) hn

/-! ### Finite sums of intervals -/

/-- A sum of a computable number of computable intervals is computable. -/
theorem intervalSum {f : X → Nat → RatioInterval}
    (hf : Computable C (c.prod nat) interval (fun q => f q.fst q.snd)) {n : X → Nat}
    (hn : Computable C c nat n) :
    Computable C c interval (fun x => RatioInterval.sum (f x) (n x)) :=
  have i := h.identity (c.prod (nat.prod interval))
  (h.natRec (s := fun q => q.snd.snd.add (f q.fst q.snd.fst))
    (h.constant c interval (RatioInterval.point FiniteRatio.zero))
    (h.intervalAdd (h.snd (h.snd i)) (h.compose hf (h.prodMk (h.fst i) (h.fst (h.snd i)))))
    hn).congr (fun _ => rfl)

/-! ### Recursion with a moving parameter -/

/-- **Recursion with a moving parameter.** Let `V x 0 j` be a computable start and let
`V x (k + 1) j` be computed from `V x k (j + 1)`. Then `V x n 0` is computable. -/
theorem descend {V : X → Nat → Nat → Y} {base : Prod X Nat → Y}
    {step : Prod X (Prod Nat Y) → Y} (hb : Computable C (c.prod nat) d base)
    (hs : Computable C (c.prod (nat.prod d)) d step)
    (first : ∀ x j, Eq (base (Prod.mk x j)) (V x Nat.zero j))
    (next : ∀ x k j, Eq (step (Prod.mk x (Prod.mk j (V x k j.succ)))) (V x k.succ j))
    {n : X → Nat} (hn : Computable C c nat n) :
    Computable C c d (fun x => V x (n x) Nat.zero) :=
  have i := h.identity (c.prod (nat.prod d))
  (h.natRec (s := fun q => step (Prod.mk q.fst
      (Prod.mk ((n q.fst).sub q.snd.fst.succ) q.snd.snd)))
    (h.compose hb (h.prodMk (h.identity c) hn))
    (h.compose hs (h.prodMk (h.fst i) (h.prodMk
      (h.natSub (h.compose hn (h.fst i)) (h.natSucc (h.fst (h.snd i)))) (h.snd (h.snd i)))))
    hn).congr (fun x =>
      let run : Nat → Y := fun k => Nat.rec (motive := fun _ => Y) (base (Prod.mk x (n x)))
        (fun k y => step (Prod.mk x (Prod.mk ((n x).sub k.succ) y))) k
      have along : ∀ k j, Eq (k.add j) (n x) → Eq (run k) (V x k j) := fun k =>
        Nat.rec (motive := fun k => ∀ j, Eq (k.add j) (n x) → Eq (run k) (V x k j))
          (fun j e => (congrArg (fun t => base (Prod.mk x t))
            (e.symm.trans (Nat.zero_add j))).trans (first x j))
          (fun k ih j e => (Eq.map₂ (fun t y => step (Prod.mk x (Prod.mk t y)))
            ((congrArg (fun t : Nat => t.sub k.succ) e.symm).trans
              (Nat.add_sub_cancel_left k.succ j))
            (ih j.succ ((Nat.succ_add k j).symm.trans e))).trans (next x k j)) k
      along (n x) Nat.zero (Nat.add_zero _))

end RecursionClosed

end Omega.Computability
