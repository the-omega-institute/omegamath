/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Calculus.Functions.Exponential.Basic
public import OmegaMath.Computability.EffectiveFunction.Basic

/-!
Omega original.

Power series with computable coefficients and a computable tail bound are effective functions. The
nested brackets of an enclosure, the bound for their absolute values and the factor of the width are
computed from the innermost bracket outwards by one bounded recursion each, so no search is used.
The exponential function, the cosine and the sine are effective, and one program computes them for
all rational domains.
-/

noncomputable section

@[expose] public section

namespace Omega.PowerSeries

open Computability
open Coding (nat ratio interval)
open FiniteRatio (Le zero one natDiv)
open RatioInterval (magnitude point ball)
open Integral (EffectiveFamily)
open JetSeq (factorial factorial_succ trigNumerator)

/-! ### The brackets from the inside outwards -/

/-- The sequence without its first `j` terms. -/
private def shift (j : Nat) (a : Nat → FiniteRatio) : Nat → FiniteRatio :=
  Nat.rec (motive := fun _ => Nat → FiniteRatio) a (fun _ b => tail b) j

private theorem shift_zero (a : Nat → FiniteRatio) (j : Nat) :
    Eq (shift j a Nat.zero) (a j) :=
  have all : ∀ i, Eq (shift j a i) (a (i.add j)) :=
    Nat.rec (motive := fun j => ∀ i, Eq (shift j a i) (a (i.add j))) (fun _ => rfl)
      (fun j ih i => (ih i.succ).trans (congrArg a (Nat.succ_add i j))) j
  (all Nat.zero).trans (congrArg a (Nat.zero_add j))

section

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
variable {X : Type u} {c : Coding X} {a e : X → Nat → FiniteRatio}
variable (ha : Computable C (c.prod nat) ratio (fun q => a q.fst q.snd))
variable (he : Computable C (c.prod nat) ratio (fun q => e q.fst q.snd))
variable {n : X → Nat} (hn : Computable C c nat n)
include h ha he hn

/-- The enclosures of a power series are computable from the coefficients, the tail bounds, the
argument and the order. -/
theorem computable_enclosure {I : X → RatioInterval} (hI : Computable C c interval I) :
    Computable C c interval (fun x => enclosure (a x) (e x) (I x) (n x)) :=
  have i := h.identity (c.prod (nat.prod interval))
  h.descend (V := fun x k j => enclosure (shift j (a x)) (shift j (e x)) (I x) k)
    (base := fun q => (point (a q.fst q.snd)).add (ball (e q.fst q.snd)))
    (step := fun q => (point (a q.fst q.snd.fst)).add ((I q.fst).mul q.snd.snd))
    (h.intervalAdd (h.point ha) (h.intervalMk (h.ratioNeg he) he))
    (h.intervalAdd (h.point (h.compose ha (h.prodMk (h.fst i) (h.fst (h.snd i)))))
      (h.intervalMul (h.compose hI (h.fst i)) (h.snd (h.snd i))))
    (fun x j => Eq.map₂ (fun s t => (point s).add (ball t)) (shift_zero (a x) j).symm
      (shift_zero (e x) j).symm)
    (fun x k j => congrArg (fun s => (point s).add
      ((I x).mul (enclosure (shift j.succ (a x)) (shift j.succ (e x)) (I x) k)))
      (shift_zero (a x) j).symm) hn

private theorem computable_bounds {B : X → FiniteRatio} (hB : Computable C c ratio B) :
    Computable C c (ratio.prod ratio) (fun x =>
      Prod.mk (majorant (a x) (e x) (B x) (n x)) (slope (a x) (e x) (B x) (n x))) :=
  have i := h.identity (c.prod (nat.prod (ratio.prod ratio)))
  have B' := h.compose hB (h.fst i)
  have m := h.fst (h.snd (h.snd i))
  h.descend (V := fun x k j => Prod.mk (majorant (shift j (a x)) (shift j (e x)) (B x) k)
      (slope (shift j (a x)) (shift j (e x)) (B x) k))
    (base := fun q => Prod.mk ((a q.fst q.snd).abs.add (e q.fst q.snd)) zero)
    (step := fun q => Prod.mk
      ((a q.fst q.snd.fst).abs.add ((B q.fst).mul q.snd.snd.fst))
      (((B q.fst).mul q.snd.snd.snd).add q.snd.snd.fst))
    (h.prodMk (h.ratioAdd (h.ratioAbs ha) he) (h.constant (c.prod nat) ratio zero))
    (h.prodMk (h.ratioAdd (h.ratioAbs (h.compose ha (h.prodMk (h.fst i) (h.fst (h.snd i)))))
        (h.ratioMul B' m))
      (h.ratioAdd (h.ratioMul B' (h.snd (h.snd (h.snd i)))) m))
    (fun x j => Eq.map₂ (fun s t => Prod.mk (s.abs.add t) zero) (shift_zero (a x) j).symm
      (shift_zero (e x) j).symm)
    (fun x k j => congrArg (fun s => Prod.mk (s.abs.add
        ((B x).mul (majorant (shift j.succ (a x)) (shift j.succ (e x)) (B x) k)))
        (slope (shift j (a x)) (shift j (e x)) (B x) k.succ)) (shift_zero (a x) j).symm) hn

/-- The bound for the absolute values of an enclosure is computable. -/
theorem computable_majorant {B : X → FiniteRatio} (hB : Computable C c ratio B) :
    Computable C c ratio (fun x => majorant (a x) (e x) (B x) (n x)) :=
  h.fst (computable_bounds h ha he hn hB)

/-- The factor of the width in an enclosure is computable. -/
theorem computable_slope {B : X → FiniteRatio} (hB : Computable C c ratio B) :
    Computable C c ratio (fun x => slope (a x) (e x) (B x) (n x)) :=
  h.snd (computable_bounds h ha he hn hB)

end

/-! ### The function of a power series -/

section

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
variable {X : Type u} {c : Coding X}
include h

/-- **Power series.** A family of power series with computable coefficients and computable tail
bounds is effective on every computable family of domains inside `[-B, B]`. -/
theorem effectiveFamily_streamExtension {a : X → Nat → FiniteRatio} {B : X → FiniteRatio}
    (t : ∀ x, TailBound (a x) (B x)) {D : X → RatioInterval}
    (ha : Computable C (c.prod nat) ratio (fun q => a q.fst q.snd))
    (he : Computable C (c.prod nat) ratio (fun q => (t q.fst).error q.snd))
    (hs : Computable C (c.prod ratio) nat (fun q => (t q.fst).stage q.snd))
    (hB : Computable C c ratio B) (hD : Computable C c interval D)
    (i : ∀ x, Le (magnitude (D x)) (B x)) :
    EffectiveFamily C c (fun x => streamExtension (t x) (D x) (i x)) :=
  have m := h.identity (c.prod (nat.prod interval))
  have j := h.identity (c.prod ratio)
  have half := h.ratioHalf (h.snd j)
  have order : Computable C (c.prod ratio) nat (fun q => (t q.fst).order q.snd) :=
    h.compose hs (h.prodMk (h.fst j) (h.ratioHalf half))
  have moved : ∀ {Y : Type} {d : Coding Y} {b : X → Nat → FiniteRatio},
      Computable C (c.prod nat) ratio (fun q => b q.fst q.snd) →
      Computable C ((c.prod d).prod nat) ratio (fun q => b q.fst.fst q.snd) := fun {_ d _} hb =>
    have k := h.identity ((c.prod d).prod nat)
    h.compose hb (h.prodMk (h.fst (h.fst k)) (h.snd k))
  ⟨hD, computable_enclosure h (a := fun q : Prod X (Prod Nat RatioInterval) => a q.fst)
      (e := fun q => (t q.fst).error) (moved ha) (moved (b := fun x => (t x).error) he)
      (h.fst (h.snd m)) (h.snd (h.snd m)),
    h.ratioMul half (h.ratioInv (h.ratioAdd
      (computable_slope h (a := fun q : Prod X FiniteRatio => a q.fst)
        (e := fun q => (t q.fst).error) (moved ha) (moved (b := fun x => (t x).error) he) order
        (h.compose hB (h.fst j)))
      (h.constant (c.prod ratio) ratio one))), order⟩

/-- **A single power series** with computable coefficients and a computable tail bound is
effective. -/
theorem effective_streamExtension {a : Nat → FiniteRatio} {B : FiniteRatio} (t : TailBound a B)
    {D : RatioInterval} (hD : Le (magnitude D) B) (ha : Computable C nat ratio a)
    (he : Computable C nat ratio t.error) (hs : Computable C ratio nat t.stage) :
    (streamExtension t D hD).Effective C :=
  have k := h.snd (h.identity (nat.prod nat))
  .of_family h (effectiveFamily_streamExtension h (fun _ => t) (h.compose ha k) (h.compose he k)
    (h.compose hs (h.snd (h.identity (nat.prod ratio)))) (h.constant nat ratio B)
    (h.constant nat interval D) (fun _ => hD))

/-! ### Series with factorials in the denominators -/

/-- Factorials of computable natural numbers are computable. -/
theorem computable_factorial {n : X → Nat} (hn : Computable C c nat n) :
    Computable C c nat (fun x => factorial (n x)) :=
  have i := h.identity (c.prod (nat.prod nat))
  (h.natRec (s := fun q => q.snd.fst.succ.mul q.snd.snd) (h.constant c nat Nat.one)
    (h.natMul (h.natSucc (h.fst (h.snd i))) (h.snd (h.snd i))) hn).congr (fun x =>
      Nat.rec (motive := fun n => Eq (Nat.rec (motive := fun _ => Nat) Nat.one
          (fun k f => k.succ.mul f) n) (factorial n)) rfl
        (fun n ih => (congrArg n.succ.mul ih).trans (factorial_succ n).symm) (n x))

/-- **Series `Σ s k x ^ k / k!`.** For a computable sequence of sequences `s` with `|s k| ≤ 1` the
functions given by these series form an effective family, on every computable family of rational
domains. -/
theorem effectiveFamily_dividedExtension {s : X → Nat → FiniteRatio} (b : ∀ x, Bounded (s x))
    {D : X → RatioInterval} (hs : Computable C (c.prod nat) ratio (fun q => s q.fst q.snd))
    (hD : Computable C c interval D) :
    EffectiveFamily C c (fun x => dividedExtension (b x) (D x)) :=
  have two : ∀ {Y : Type u} (d : Coding Y), Computable C d nat (fun _ => Nat.one.succ) :=
    fun d => h.constant d nat Nat.one.succ
  have reach' : Computable C c nat (fun x => reach (D x)) :=
    h.natPow (two c) (h.ceilLog2 (h.magnitude hD))
  have one' : ∀ {Y : Type u} (d : Coding Y), Computable C d nat (fun _ => Nat.one) :=
    fun d => h.constant d nat Nat.one
  have i := h.identity (c.prod nat)
  have j := h.identity (c.prod ratio)
  have k := h.natMul reach' (two c)
  have first := h.compose k (h.fst i)
  have second := h.compose k (h.fst j)
  effectiveFamily_streamExtension h (fun x => dividedTail (b x) (reach_pos (D x)))
    (h.ratioMul hs (h.natDiv (h.constant (c.prod nat) nat Nat.one)
      (computable_factorial h (h.snd i))))
    (h.natDiv (h.natPow first (h.natSub first (h.snd i))) (computable_factorial h (h.snd i)))
    (h.ceilLog2 (h.ratioMul (h.natDiv (h.natPow second second)
      (h.constant (c.prod ratio) nat Nat.one)) (h.ratioInv (h.snd j))))
    (h.natDiv reach' (one' c)) hD (fun x => magnitude_le_reach (D x))

/-- The pairs of signs of the cosine and the sine are computable. -/
private theorem computable_signs {n : X → Nat} (hn : Computable C c nat n) :
    Computable C c (Coding.int.prod Coding.int) (fun x =>
      Prod.mk (trigNumerator (n x)).cos (trigNumerator (n x)).sin) :=
  have i := h.snd (h.snd (h.identity (c.prod (nat.prod (Coding.int.prod Coding.int)))))
  (h.natRec (s := fun q : Prod X (Prod Nat (Prod Int Int)) =>
      Prod.mk q.snd.snd.snd.neg q.snd.snd.fst)
    (h.constant c (Coding.int.prod Coding.int) (Prod.mk Int.one Int.zero))
    (h.prodMk (h.intNeg (h.snd i)) (h.fst i)) hn).congr (fun x =>
      Nat.rec (motive := fun n => Eq (Nat.rec (motive := fun _ => Prod Int Int)
          (Prod.mk Int.one Int.zero) (fun _ v => Prod.mk v.snd.neg v.fst) n)
          (Prod.mk (trigNumerator n).cos (trigNumerator n).sin)) rfl
        (fun _ ih => congrArg (fun v : Prod Int Int => Prod.mk v.snd.neg v.fst) ih) (n x))

private theorem computable_ofInt {z : X → Int} (hz : Computable C c Coding.int z) :
    Computable C c ratio (fun x => FiniteRatio.ofInt (z x)) :=
  h.ratioMk hz (h.constant c nat Nat.zero)

variable {D : X → RatioInterval} (hD : Computable C c interval D)
include hD

/-- **The exponential function is effective**, as a function of its rational domain. -/
theorem effectiveFamily_exp : EffectiveFamily C c (fun x => exp (D x)) :=
  effectiveFamily_dividedExtension h (fun _ => bounded_ones)
    (h.constant (c.prod nat) ratio one) hD

/-- **The cosine is effective**, as a function of its rational domain. -/
theorem effectiveFamily_cos : EffectiveFamily C c (fun x => cos (D x)) :=
  effectiveFamily_dividedExtension h (fun _ => bounded_cosSigns)
    (computable_ofInt h (h.fst (computable_signs h (h.snd (h.identity (c.prod nat)))))) hD

/-- **The sine is effective**, as a function of its rational domain. -/
theorem effectiveFamily_sin : EffectiveFamily C c (fun x => sin (D x)) :=
  effectiveFamily_dividedExtension h (fun _ => bounded_sinSigns)
    (computable_ofInt h (h.snd (computable_signs h (h.snd (h.identity (c.prod nat)))))) hD

end

section

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C) (D : RatioInterval)
include h

/-- **The exponential function is effective** on every rational interval. -/
theorem effective_exp : (exp D).Effective C :=
  .of_family h (effectiveFamily_exp h (h.constant nat interval D))

/-- **The cosine is effective** on every rational interval. -/
theorem effective_cos : (cos D).Effective C :=
  .of_family h (effectiveFamily_cos h (h.constant nat interval D))

/-- **The sine is effective** on every rational interval. -/
theorem effective_sin : (sin D).Effective C :=
  .of_family h (effectiveFamily_sin h (h.constant nat interval D))

end

end Omega.PowerSeries
