/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.IntervalMachine.Arithmetic
public import OmegaMath.Computability.Machine.Effective
public import OmegaMath.Computability.Recursive.Ratio
public import OmegaMath.Computability.Recursive.Search

/-!
Omega original.

Effective machines that emit ordered, nested rational intervals of width at most `2^-k` at step
`k`. For every class of functions closed under recursion they are closed under sums, negatives,
products and inverses away from zero, and they contain all rational constants. Their readouts are
exactly the computable sequences of such intervals. For a class closed under search, such as the
total recursive functions, every effective machine with ordered nested intervals of widths tending
to zero reaches this rate when it is read at steps found by search.
-/

noncomputable section

@[expose] public section

namespace Omega.IntervalMachine

open Omega FiniteRatio Omega.Computability
open Coding (nat ratio interval)

/-- The machine is effective for the class `C`, and its intervals are ordered, nested and at most
`2^-k` wide at step `k`. -/
def IsEffective (C : (Nat → Nat) → Prop) {S : Type u} (M : Machine RatioInterval S) : Prop :=
  And (M.Effective C interval) (IsDyadic M)

/-- An effective machine for a class is effective for every larger class. -/
theorem IsEffective.mono {C D : (Nat → Nat) → Prop} {S : Type u} {M : Machine RatioInterval S}
    (sub : ∀ g, C g → D g) (h : IsEffective C M) : IsEffective D M :=
  And.intro (h.left.mono sub) h.right

section

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
variable {S : Type u} {T : Type v}
variable {M : Machine RatioInterval S} {N : Machine RatioInterval T}
include h

/-! ### Computable sequences of intervals -/

/-- **Effective machines and computable sequences of intervals.** A sequence of intervals is the
readout of an effective machine in this sense exactly when it is computable, ordered, nested and
of width at most `2^-k` at level `k`. -/
theorem exists_isEffective_reads_iff (I : Nat → RatioInterval) :
    Iff (Exists (fun S : Type => Exists (fun M : Machine RatioInterval S =>
        And (IsEffective C M) (M.Reads I))))
      (And (Computable C nat interval I) (RatioInterval.Sequence.IsDyadic I)) :=
  Iff.intro
    (fun hS => hS.elim (fun _ hM => hM.elim (fun _ hI => And.intro
      (Machine.computable_of_reads h hI.left.left hI.right)
      ((isDyadic_iff_of_reads hI.right).mp hI.left.right))))
    (fun hI => Exists.intro Nat (Exists.intro (Machine.ofStream I) (And.intro
      (And.intro ((Machine.effective_ofStream_iff h I).mpr hI.left)
        ((isDyadic_ofStream_iff I).mpr hI.right)) (Machine.reads_ofStream I))))

/-- The counting machine of a sequence of intervals is effective exactly when the sequence is
computable, ordered, nested and of width at most `2^-k` at level `k`. -/
theorem isEffective_ofStream_iff (I : Nat → RatioInterval) : Iff
    (IsEffective C (Machine.ofStream I))
    (And (Computable C nat interval I) (RatioInterval.Sequence.IsDyadic I)) :=
  Iff.intro
    (fun g => And.intro ((Machine.effective_ofStream_iff h I).mp g.left)
      ((isDyadic_ofStream_iff I).mp g.right))
    (fun g => And.intro ((Machine.effective_ofStream_iff h I).mpr g.left)
      ((isDyadic_ofStream_iff I).mpr g.right))

/-- **Rational constants.** The machine that always emits `[r, r]` is effective. -/
theorem isEffective_const (r : FiniteRatio) :
    IsEffective C (Machine.ofStream (RatioInterval.Sequence.const r)) :=
  (isEffective_ofStream_iff h _).mpr (And.intro
    (h.constant nat interval (RatioInterval.point r)) (RatioInterval.Sequence.isDyadic_const r))

/-! ### Negatives and sums -/

/-- **Negatives** of effective interval machines are effective. -/
theorem isEffective_neg (hM : IsEffective C M) : IsEffective C (neg M) :=
  And.intro (Machine.effective_post h (h.intervalNeg (h.identity interval)) hM.left)
    (isDyadic_neg hM.right)

/-- **Sums** of effective interval machines are effective. -/
theorem isEffective_add (hM : IsEffective C M) (hN : IsEffective C N) :
    IsEffective C (add M N) :=
  have i := h.identity (interval.prod interval)
  And.intro (Machine.effective_pair h (h.intervalAdd (h.fst i) (h.snd i))
    (Machine.effective_skip hM.left Nat.one) (Machine.effective_skip hN.left Nat.one))
    (isDyadic_add hM.right hN.right)

/-! ### Products -/

/-- The product machine of two effective machines is effective, for all exponents and without any
condition on the intervals. -/
theorem effective_mul (s t : Nat) (hM : M.Effective C interval) (hN : N.Effective C interval) :
    (mul s t M N).Effective C interval :=
  have i := h.identity (interval.prod interval)
  Machine.effective_pair h (h.intervalMul (h.fst i) (h.snd i))
    (Machine.effective_skip hM t.succ) (Machine.effective_skip hN s.succ)

/-- **Products.** Let the interval of `M` at step `t + 1` have magnitude at most `2^s`, and that of
`N` at step `s + 1` magnitude at most `2^t`. Then the product machine of two effective interval
machines is effective. -/
theorem isEffective_mul {s t : Nat} (hM : IsEffective C M) (hN : IsEffective C N)
    (hs : ∀ I, Eq (M.readout t.succ) (Option.some I) → Le I.magnitude (FiniteRatio.twoPow s))
    (ht : ∀ J, Eq (N.readout s.succ) (Option.some J) → Le J.magnitude (FiniteRatio.twoPow t)) :
    IsEffective C (mul s t M N) :=
  And.intro (effective_mul h s t hM.left hN.left) (isDyadic_mul hM.right hN.right hs ht)

/-- With the exponents read off the two first intervals, every product of two effective interval
machines is effective. -/
theorem isEffective_mul_magnitudeLevel (hM : IsEffective C M) (hN : IsEffective C N) :
    IsEffective C (mul (magnitudeLevel M) (magnitudeLevel N) M N) :=
  And.intro (effective_mul h _ _ hM.left hN.left) (isDyadic_mul_magnitudeLevel hM.right hN.right)

/-! ### Inverses -/

/-- The inverse machine of an effective machine is effective, for all parameters and without any
condition on the intervals. -/
theorem effective_inv (n t : Nat) (hM : M.Effective C interval) :
    (inv n t M).Effective C interval :=
  Machine.effective_post h (h.intervalInv (h.identity interval)) (Machine.effective_skip hM _)

/-- **Inverses.** If the interval of an effective interval machine at step `n` lies at distance at
least `2^-t` on one side of zero, its inverse machine is effective. -/
theorem isEffective_inv {n t : Nat} (hM : IsEffective C M) (far : FarFromZero n t M) :
    IsEffective C (inv n t M) :=
  And.intro (effective_inv h n t hM.left) (isDyadic_inv hM.right far).left

/-- **Every number away from zero has an effective inverse.** If the interval of an effective
interval machine at some step `n` does not contain zero, there is an effective interval machine on
the same states whose product with it overlaps `[1, 1]` at every step, for all exponents of the
product. -/
theorem exists_isEffective_inverse {n : Nat} (hM : IsEffective C M)
    (away : ∀ I, Eq (M.readout n) (Option.some I) → RatioInterval.AvoidsZero I) :
    Exists (fun N : Machine RatioInterval S => And (IsEffective C N)
      (∀ s t, Overlap (mul s t M N)
        (Machine.ofStream (RatioInterval.Sequence.const FiniteRatio.one)))) :=
  have g := isDyadic_inv_gapLevel hM.right away
  Exists.intro (inv n (gapLevel n M) M) (And.intro
    (And.intro (effective_inv h n _ hM.left) g.right) (overlap_mul_inv hM.right g.left))

/-! ### Reading at later steps -/

/-- The reading steps obtained from a computable modulus are computable. -/
theorem sampleLevel_mem {μ : FiniteRatio → Nat} (hμ : Computable C ratio nat μ) :
    C (RatioInterval.Sequence.sampleLevel μ) :=
  have i := h.identity (nat.prod (nat.prod nat))
  have j := h.natSucc (h.fst (h.snd i))
  h.computable_nat_iff.mp (h.natRec
    (s := fun p => Nat.max p.snd.snd
      (Nat.max p.snd.fst.succ (μ (FiniteRatio.dyadic p.snd.fst.succ))))
    (h.constant nat nat (μ (FiniteRatio.dyadic Nat.zero)))
    (h.natMax (h.snd (h.snd i)) (h.natMax j (h.compose hμ (h.dyadic j)))) (h.identity nat))

/-- **Reaching the rate.** An effective machine with ordered nested intervals and a computable
modulus `μ` for their widths becomes an effective interval machine when it is read at the greatest
of `j` and `μ (2^-j)` for `j ≤ k`. -/
theorem isEffective_resample {I : Nat → RatioInterval} {μ : FiniteRatio → Nat}
    (hM : M.Effective C interval) (hμ : Computable C ratio nat μ) (r : M.Reads I)
    (o : RatioInterval.Sequence.Ordered I) (n : RatioInterval.Sequence.Nested I)
    (m : RatioInterval.Sequence.Modulus μ I) :
    IsEffective C (Machine.resample (RatioInterval.Sequence.sampleLevel μ) M) :=
  And.intro (Machine.effective_resample h (sampleLevel_mem h hμ) hM) (isDyadic_resample r o n m)

end

/-! ### Reaching the rate by search -/

/-- Zero if the interval `I n` is at most `2^-k` wide, and one otherwise. -/
def tooWide (I : Nat → RatioInterval) (p : Prod Nat Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) Nat.zero.succ Nat.zero
    (FiniteRatio.ble (I p.snd).width.abs (dyadic p.fst))

/-- The test is zero exactly for the intervals that are narrow enough. -/
theorem tooWide_iff {I : Nat → RatioInterval} {k n : Nat} :
    Iff (Eq (tooWide I (Prod.mk k n)) Nat.zero) (Le (I n).width.abs (dyadic k)) :=
  have general : ∀ b : Bool, Iff (Eq (Bool.rec (motive := fun _ => Nat) Nat.zero.succ Nat.zero b)
      Nat.zero) (Eq b Bool.true) := fun b =>
    Bool.rec (motive := fun b => Iff (Eq (Bool.rec (motive := fun _ => Nat) Nat.zero.succ Nat.zero
        b) Nat.zero) (Eq b Bool.true))
      (Iff.intro (fun e => False.elim (Nat.succ_ne_zero Nat.zero e))
        (fun e => False.elim (Bool.ne_true_of_eq_false rfl e)))
      (Iff.intro (fun _ => rfl) (fun _ => rfl)) b
  (general _).trans FiniteRatio.ble_iff

/-- **With search no modulus is needed.** Let the class be closed under recursion and search, as the
total recursive functions are, and let an effective machine have ordered nested intervals that
become as narrow as one likes. Then a search gives reading steps in the class at which the machine
is an effective interval machine, and what is read there overlaps the machine itself at every
step. -/
theorem exists_isEffective_resample {C : (Nat → Nat) → Prop} (hC : SearchClosed C) {S : Type u}
    {M : Machine RatioInterval S} {I : Nat → RatioInterval} (hM : M.Effective C interval)
    (r : M.Reads I) (o : RatioInterval.Sequence.Ordered I) (n : RatioInterval.Sequence.Nested I)
    (small : ∀ k, Exists (fun n => Le (I n).width.abs (dyadic k))) :
    Exists (fun f : Nat → Nat => And (C f)
      (And (IsEffective C (Machine.resample f M)) (Overlap (Machine.resample f M) M))) :=
  have h := hC.closed
  have ends : ∀ k, Exists (fun n => Eq (tooWide I (Prod.mk k n)) Nat.zero) := fun k =>
    (small k).elim (fun n l => Exists.intro n (tooWide_iff.mpr l))
  let f : Nat → Nat := fun k => leastZero (fun n => tooWide I (Prod.mk k n)) (ends k)
  have least := fun k => isLeastZero_leastZero (ends k)
  have rate : ∀ k, Le (I (f k)).width.abs (dyadic k) := fun k => tooWide_iff.mp (least k).left
  have mono : RatioInterval.Sequence.Monotone f := fun k m l =>
    (Nat.lt_or_ge (f m) (f k)).elim (fun g => False.elim ((least k).right (f m) g
      (tooWide_iff.mpr (FiniteRatio.le_trans (rate m) (FiniteRatio.dyadic_le_iff.mpr l)))))
      (fun g => g)
  have i := h.identity (nat.prod nat)
  have test : Computable C (nat.prod nat) nat (tooWide I) :=
    h.boolCases (h.constant (nat.prod nat) nat Nat.zero.succ)
      (h.constant (nat.prod nat) nat Nat.zero)
      (h.ratioBle (h.ratioAbs (h.width (h.compose (Machine.computable_of_reads h hM r) (h.snd i))))
        (h.dyadic (h.fst i)))
  have hf : C f :=
    h.computable_nat_iff.mp (computable_search hC (Coding.bijective_nat.recodes h) test ends)
  have read := Machine.reads_resample mono r
  Exists.intro f (And.intro hf (And.intro
    (And.intro (Machine.effective_resample h hf hM) (Exists.intro _ (And.intro read
      (RatioInterval.Sequence.IsDyadic.mk (RatioInterval.Sequence.ordered_sample o f)
        (RatioInterval.Sequence.nested_sample n mono) rate))))
    ((overlap_iff_of_reads read r).mpr (RatioInterval.Sequence.overlap_sample n n
      (RatioInterval.Sequence.overlap_self_iff.mpr o) f (fun k => k)))))

end Omega.IntervalMachine
