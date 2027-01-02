/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.IntervalMachine.Arithmetic
public import OmegaMath.Arithmetic.RatioInterval.Sequence.PolynomialRoot

/-!
Omega original.

Two machines for a polynomial with rational coefficients. The first evaluates it on the intervals
of a given machine and starts late enough for the dyadic rate. The second has intervals as its
states and halves an interval across which the polynomial changes sign. Evaluating the polynomial
on its root machine gives intervals that overlap zero at every step.
-/

noncomputable section

@[expose] public section

namespace Omega.IntervalMachine

open Omega FiniteRatio
open Omega.RatioPolynomial (value horner slopeBound)
open Omega.RatioInterval (SignChange Rises halve)
open Omega.RatioInterval.Sequence (bisect sample shift const)

/-! ### The value of a polynomial -/

/-- The number of steps by which the evaluation of `p` starts later: the least exponent `s` for
which `2^s` is at least the slope bound of `p` on the first interval of the machine. -/
def evaluationLevel {S : Type u} (p : List FiniteRatio) (M : Machine RatioInterval S) : Nat :=
  leastExponent (slopeBound p (M.output M.start))

/-- The machine with the values of the polynomial `p`, by Horner's rule on intervals. -/
def polynomial {S : Type u} (p : List FiniteRatio) (M : Machine RatioInterval S) :
    Machine RatioInterval S :=
  Machine.post (horner p) (Machine.skip (evaluationLevel p M) M)

/-- The evaluation machine reads out the interval value of `p` at level `k + s`, where `s` is the
number of skipped steps. -/
theorem reads_polynomial {S : Type u} (p : List FiniteRatio) {M : Machine RatioInterval S}
    {I : Nat → RatioInterval} (h : M.Reads I) :
    (polynomial p M).Reads (sample (shift (evaluationLevel p M)) (RatioPolynomial.evaluate p I)) :=
  Machine.reads_post (horner p) (Machine.reads_skip h (evaluationLevel p M))

/-- **Values of polynomials stay in the class.** If a machine is ordered, nested and at most `2^-k`
wide at step `k`, so is the machine with the values of a polynomial. -/
theorem isDyadic_polynomial {S : Type u} (p : List FiniteRatio) {M : Machine RatioInterval S}
    (h : IsDyadic M) : IsDyadic (polynomial p M) :=
  h.elim (fun _ hI => Exists.intro _ (And.intro (reads_polynomial p hI.left)
    (RatioPolynomial.isDyadic_horner p hI.right
      (Eq.subst (motive := fun J => Le (slopeBound p J) (twoPow (evaluationLevel p M)))
        (Option.some.inj (hI.left Nat.zero)) (le_twoPow_leastExponent _)))))

/-- The values of a polynomial at two overlapping machines overlap. The machines must not stop and
their intervals must be nested. -/
theorem overlap_polynomial {S : Type u} {T : Type v} (p : List FiniteRatio)
    {M : Machine RatioInterval S} {N : Machine RatioInterval T} (hM : IsNested M)
    (hN : IsNested N) (h : Overlap M N) : Overlap (polynomial p M) (polynomial p N) :=
  hM.elim (fun _ hI => hN.elim (fun _ hJ =>
    (overlap_iff_of_reads (reads_polynomial p hI.left) (reads_polynomial p hJ.left)).mpr
      (RatioPolynomial.overlap_sample_evaluate p hI.right hJ.right
        ((overlap_iff_of_reads hI.left hJ.left).mp h) _ _)))

/-- If a polynomial changes sign across every interval of a machine that does not stop, its values
at the machine overlap zero at every step. -/
theorem overlap_polynomial_zero {S : Type u} {p : List FiniteRatio}
    {M : Machine RatioInterval S} {I : Nat → RatioInterval} (h : M.Reads I)
    (change : ∀ k, SignChange (value p) (I k)) :
    Overlap (polynomial p M) (Machine.ofStream (const zero)) :=
  (overlap_iff_of_reads (reads_polynomial p h) (Machine.reads_ofStream _)).mpr
    (fun _ => (RatioInterval.mem_iff_of_ordered (RatioPolynomial.ordered_horner p _)).mp
      (RatioInterval.zero_mem_horner (change _)))

/-! ### Bisection -/

/-- The bisection machine of a function `f`: its state is an interval, which it emits, and the next
state is the half chosen by the sign of `f` at the midpoint. -/
def bisection (f : FiniteRatio → FiniteRatio) (I : RatioInterval) :
    Machine RatioInterval RatioInterval :=
  ⟨I, fun J => Prod.mk J (Option.some (halve f J))⟩

/-- The bisection machine reads out the sequence of halvings. -/
theorem reads_bisection (f : FiniteRatio → FiniteRatio) (I : RatioInterval) :
    (bisection f I).Reads (bisect f I) := fun k =>
  congrArg (Option.map (bisection f I).output)
    (Nat.rec (motive := fun k => Eq ((bisection f I).state k) (Option.some (bisect f I k))) rfl
      (fun _ ih => congrArg (bisection f I).advance ih) k)

/-- The bisection machine started at the absolute numerator of the width, from where on its
intervals are narrow enough. -/
def bisectionRoot (f : FiniteRatio → FiniteRatio) (I : RatioInterval) :
    Machine RatioInterval RatioInterval :=
  Machine.skip I.width.num.natAbs (bisection f I)

/-- The late bisection machine reads out the later halvings. -/
theorem reads_bisectionRoot (f : FiniteRatio → FiniteRatio) (I : RatioInterval) :
    (bisectionRoot f I).Reads (sample (shift I.width.num.natAbs) (bisect f I)) :=
  Machine.reads_skip (reads_bisection f I) I.width.num.natAbs

/-- The late bisection machine of an ordered interval is ordered, nested and at most `2^-k` wide at
step `k`, for every function. -/
theorem isDyadic_bisectionRoot (f : FiniteRatio → FiniteRatio) {I : RatioInterval}
    (o : RatioInterval.Ordered I) : IsDyadic (bisectionRoot f I) :=
  Exists.intro _ (And.intro (reads_bisectionRoot f I)
    (RatioInterval.Sequence.isDyadic_bisect_widthLevel f o))

/-! ### The root of a polynomial -/

/-- The function `f` if its value at the upper endpoint of `I` is at least the value at the lower
one, and its negative otherwise. -/
def orient (f : FiniteRatio → FiniteRatio) (I : RatioInterval) : FiniteRatio → FiniteRatio :=
  fun x => Int.rec (motive := fun _ => FiniteRatio) (fun _ => f x) (fun _ => (f x).neg)
    ((f I.upper).sub (f I.lower)).num

private theorem orient_elim {f : FiniteRatio → FiniteRatio} {I : RatioInterval}
    (P : (FiniteRatio → FiniteRatio) → Prop) (h : Le (f I.lower) (f I.upper) → P f)
    (g : Lt (f I.upper) (f I.lower) → P (fun x => (f x).neg)) : P (orient f I) :=
  have order := FiniteRatio.zero_le_iff_num_nonneg (x := (f I.upper).sub (f I.lower))
  have sub := FiniteRatio.sub_nonneg_iff (a := f I.lower) (b := f I.upper)
  Int.rec (motive := fun t => (Int.NonNeg t → Le (f I.lower) (f I.upper)) →
      (Le (f I.lower) (f I.upper) → Int.NonNeg t) →
      P (fun x => Int.rec (motive := fun _ => FiniteRatio) (fun _ => f x) (fun _ => (f x).neg) t))
    (fun n l _ => h (l (Int.NonNeg.mk n)))
    (fun n _ r => g (lt_iff_not_le.mpr (fun l => Int.not_nonneg_negSucc n (r l))))
    ((f I.upper).sub (f I.lower)).num (fun n => sub.mp (order.mpr n))
      (fun l => order.mp (sub.mpr l))

/-- If `f` changes sign across `I`, in either direction, then the oriented function is at most zero
at the lower endpoint and at least zero at the upper one. -/
theorem rises_orient {f : FiniteRatio → FiniteRatio} {I : RatioInterval} (h : SignChange f I) :
    Rises (orient f I) I :=
  orient_elim (fun g => Rises g I)
    (fun l => h.elim (fun r => r) (fun r => And.intro (FiniteRatio.le_trans l r.right)
      (FiniteRatio.le_trans r.left l)))
    (fun l => h.elim
      (fun r => And.intro (FiniteRatio.neg_nonpos (FiniteRatio.le_trans r.right l.left))
        (FiniteRatio.neg_nonneg (FiniteRatio.le_trans l.left r.left)))
      (fun r => And.intro (FiniteRatio.neg_nonpos r.left) (FiniteRatio.neg_nonneg r.right)))

/-- Where the oriented function rises through zero, the function itself changes sign. -/
theorem signChange_of_rises_orient {f : FiniteRatio → FiniteRatio} {I J : RatioInterval}
    (h : Rises (orient f I) J) : SignChange f J :=
  orient_elim (fun g => Rises g J → SignChange f J) (fun _ r => Or.inl r)
    (fun _ r => RatioInterval.signChange_of_neg r) h

/-- The root machine of the polynomial `p` and the starting interval `I`: bisection for the sign of
`p`, or of its negative if `p` has the greater value at the lower endpoint. -/
def root (p : List FiniteRatio) (I : RatioInterval) : Machine RatioInterval RatioInterval :=
  bisectionRoot (orient (value p) I) I

/-- **The root machine.** If the polynomial `p` changes sign across the ordered interval `I`, its
root machine is ordered, nested and at most `2^-k` wide at step `k`, all its intervals lie inside
`I`, and `p` changes sign across every one of them. -/
theorem root_enclosure {p : List FiniteRatio} {I : RatioInterval} (o : RatioInterval.Ordered I)
    (h : SignChange (value p) I) : And (IsDyadic (root p I))
      (∀ k J, Eq ((root p I).readout k) (Option.some J) →
        And (RatioInterval.Inside J I) (SignChange (value p) J)) :=
  And.intro (isDyadic_bisectionRoot _ o) (fun k _ e =>
    Eq.subst (motive := fun J => And (RatioInterval.Inside J I) (SignChange (value p) J))
      (Option.some.inj ((reads_bisectionRoot _ I k).symm.trans e))
      (And.intro (RatioInterval.Sequence.bisect_inside _ o _)
        (signChange_of_rises_orient (RatioInterval.Sequence.rises_bisect (rises_orient h) _))))

/-- **The polynomial vanishes at its root machine.** The values of `p` at its root machine are
ordered, nested and at most `2^-k` wide at step `k`, and contain zero at every step. -/
theorem polynomial_root {p : List FiniteRatio} {I : RatioInterval} (o : RatioInterval.Ordered I)
    (h : SignChange (value p) I) : And (IsDyadic (polynomial p (root p I)))
      (Overlap (polynomial p (root p I)) (Machine.ofStream (const zero))) :=
  And.intro (isDyadic_polynomial p (isDyadic_bisectionRoot _ o))
    (overlap_polynomial_zero (reads_bisectionRoot _ I) (fun _ => signChange_of_rises_orient
      (RatioInterval.Sequence.rises_bisect (rises_orient h) _)))

/-- **The root does not depend on the start.** Let the interval value of the derivative of `p` on
`K` avoid zero. Then the root machines of any two ordered intervals inside `K` across which `p`
changes sign overlap at every step. -/
theorem overlap_root {p : List FiniteRatio} {I J K : RatioInterval}
    (avoid : RatioInterval.AvoidsZero
      (horner (CoeffList.hasse RatioPolynomial.ratios Nat.one p) K))
    (oI : RatioInterval.Ordered I) (oJ : RatioInterval.Ordered J) (iI : RatioInterval.Inside I K)
    (iJ : RatioInterval.Inside J K) (hI : SignChange (value p) I) (hJ : SignChange (value p) J) :
    Overlap (root p I) (root p J) :=
  have inside : ∀ {L : RatioInterval}, RatioInterval.Ordered L → RatioInterval.Inside L K →
      ∀ k, RatioInterval.Inside (bisect (orient (value p) L) L k) K := fun o i k =>
    have b := RatioInterval.Sequence.bisect_inside (orient (value p) _) o k
    And.intro (FiniteRatio.le_trans i.left b.left) (FiniteRatio.le_trans b.right i.right)
  (overlap_iff_of_reads (reads_bisectionRoot _ I) (reads_bisectionRoot _ J)).mpr (fun _ =>
    RatioInterval.overlap_of_derivative_avoidsZero p avoid
      (RatioInterval.Sequence.ordered_bisect _ oI _) (RatioInterval.Sequence.ordered_bisect _ oJ _)
      (inside oI iI _) (inside oJ iJ _)
      (signChange_of_rises_orient (RatioInterval.Sequence.rises_bisect (rises_orient hI) _))
      (signChange_of_rises_orient (RatioInterval.Sequence.rises_bisect (rises_orient hJ) _)))

end Omega.IntervalMachine
