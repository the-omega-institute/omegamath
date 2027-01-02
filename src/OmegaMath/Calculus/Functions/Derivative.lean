/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.PowerSeries
public import OmegaMath.Calculus.Functions.PrimitiveRules
public import OmegaMath.Calculus.PolynomialError.Enclosure

/-!
Omega original.

Power series and termwise derivatives. If `b n = (n + 1) a (n + 1)`, the difference of the values of
the series with coefficients `a` at two rational points `x ≤ y` overlaps `y - x` times the value of
the series with coefficients `b` on `[x, y]`, at every order. The series `a` is therefore a
primitive of the series `b`, and the integral of `b` from `x` to `y` is the difference of the values
of `a`.

No limit enters: the partial sum of `a` of order `n + 1` is a polynomial whose derivative is the
partial sum of `b` of order `n`, and its increment is a common point of both intervals.
-/

noncomputable section

@[expose] public section

namespace Omega.PowerSeries

open FiniteRatio (Le Equivalent zero natDiv)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Overlap point magnitude)
open RatioPolynomial (ratios ratiosLaws derivativeAt)
open CoeffList (coeff)

/-! ### The coefficients of a partial sum -/

/-- The coefficient of degree `i ≤ n` of the partial sum of order `n` is `a i`. -/
theorem coeff_coefficients_of_le (a : Nat → FiniteRatio) {n i : Nat} (h : Nat.le i n) :
    Eq (coeff ratios (coefficients a n) i) (a i) :=
  Nat.rec (motive := fun n => ∀ (a : Nat → FiniteRatio) (i : Nat), Nat.le i n →
      Eq (coeff ratios (coefficients a n) i) (a i))
    (fun a i => Nat.rec (motive := fun i => Nat.le i Nat.zero →
        Eq (coeff ratios (coefficients a Nat.zero) i) (a i)) (fun _ => rfl)
      (fun i _ h => False.elim (Nat.not_succ_le_zero i h)) i)
    (fun n ih a i => Nat.rec (motive := fun i => Nat.le i n.succ →
        Eq (coeff ratios (coefficients a n.succ) i) (a i)) (fun _ => rfl)
      (fun i _ h => ih (tail a) i (Nat.le_of_succ_le_succ h)) i) n a i h

/-- The partial sum of order `n` has no term of degree greater than `n`. -/
theorem coeff_coefficients_of_lt (a : Nat → FiniteRatio) {n i : Nat} (h : Nat.lt n i) :
    Eq (coeff ratios (coefficients a n) i) zero :=
  Nat.rec (motive := fun n => ∀ (a : Nat → FiniteRatio) (i : Nat), Nat.lt n i →
      Eq (coeff ratios (coefficients a n) i) zero)
    (fun a i => Nat.rec (motive := fun i => Nat.lt Nat.zero i →
        Eq (coeff ratios (coefficients a Nat.zero) i) zero)
      (fun h => False.elim (Nat.not_succ_le_zero Nat.zero h)) (fun _ _ _ => rfl) i)
    (fun n ih a i => Nat.rec (motive := fun i => Nat.lt n.succ i →
        Eq (coeff ratios (coefficients a n.succ) i) zero)
      (fun h => False.elim (Nat.not_succ_le_zero n.succ h))
      (fun i _ h => ih (tail a) i (Nat.le_of_succ_le_succ h)) i) n a i h

/-- Two series with equal coefficients have equal partial sums. -/
theorem partialSum_congr {a b : Nat → FiniteRatio} (h : ∀ n, Equivalent (a n) (b n)) (n : Nat)
    (x : FiniteRatio) : Equivalent (partialSum a n x) (partialSum b n x) :=
  Nat.rec (motive := fun n => ∀ a b : Nat → FiniteRatio, (∀ n, Equivalent (a n) (b n)) →
      Equivalent (partialSum a n x) (partialSum b n x))
    (fun _ _ h => FiniteRatio.add_congr (h Nat.zero) (equivalent_refl _))
    (fun _ ih a b h => FiniteRatio.add_congr (h Nat.zero)
      (FiniteRatio.mul_congr (equivalent_refl x) (ih (tail a) (tail b) (fun k => h k.succ))))
    n a b h

/-- The partial sums at zero are the first coefficient. -/
theorem partialSum_zero (a : Nat → FiniteRatio) (n : Nat) :
    Equivalent (partialSum a n zero) (a Nat.zero) :=
  Nat.rec (motive := fun n => ∀ a : Nat → FiniteRatio,
      Equivalent (partialSum a n zero) (a Nat.zero))
    (fun _ => ratiosLaws.add_of_right_zero _ (FiniteRatio.zero_mul zero))
    (fun _ _ _ => ratiosLaws.add_of_right_zero _ (FiniteRatio.zero_mul _)) n a

private theorem binomial_one_right (n : Nat) : Eq (Nat.binomial n Nat.one) n :=
  Nat.rec (motive := fun n => Eq (Nat.binomial n Nat.one) n) rfl
    (fun n ih => (Eq.map₂ Nat.add (Nat.binomial_zero_right n) ih).trans
      (Nat.add_comm Nat.zero.succ n)) n

/-- `b` is the sequence of coefficients of the termwise derivative of the series with coefficients
`a`. -/
def IsDerivative (b a : Nat → FiniteRatio) : Prop :=
  ∀ n, Equivalent (b n) ((natDiv n.succ Nat.one).mul (a n.succ))

/-- The derivative of the partial sum of order `n + 1` is the partial sum of order `n` of the
termwise derivative. -/
theorem derivativeAt_coefficients {a b : Nat → FiniteRatio} (h : IsDerivative b a) (n : Nat)
    (x : FiniteRatio) :
    Equivalent (derivativeAt Nat.one (coefficients a n.succ) x) (partialSum b n x) :=
  let p := coefficients a n.succ
  CoeffList.aeval_congr ratiosLaws ratiosLaws (ratios.isHom_id ratiosLaws) (fun i =>
    have step : Equivalent (coeff ratios (CoeffList.hasse ratios Nat.one p) i)
        (ratios.nsmul i.succ (coeff ratios p i.succ)) :=
      equivalent_trans (CoeffList.coeff_hasse ratiosLaws Nat.one p i)
        (ratiosLaws.of_eq (congrArg (fun m => ratios.nsmul m (coeff ratios p i.succ))
          (binomial_one_right i.succ)))
    (Nat.lt_or_ge n i).elim
      (fun l => equivalent_trans step (equivalent_trans
        (ratiosLaws.nsmul_zero i.succ
          (ratiosLaws.of_eq (coeff_coefficients_of_lt a (Nat.succ_le_succ l))))
        (equivalent_symm (ratiosLaws.of_eq (coeff_coefficients_of_lt b l)))))
      (fun l => equivalent_trans step (equivalent_trans
        (ratiosLaws.of_eq (congrArg (ratios.nsmul i.succ)
          (coeff_coefficients_of_le a (Nat.succ_le_succ l))))
        (equivalent_trans (Integral.nsmul_eq i.succ (a i.succ))
          (equivalent_trans (equivalent_symm (h i))
            (equivalent_symm (ratiosLaws.of_eq (coeff_coefficients_of_le b l))))))))
    (equivalent_refl x)

/-! ### Differences of values -/

/-- For `x ≤ y` the increment of the partial sum of order `n + 1` from `x` to `y` lies in `y - x`
times the enclosure of order `n` of the termwise derivative on `[x, y]`. -/
theorem increment_mem_enclosure {a b e : Nat → FiniteRatio} (h : IsDerivative b a)
    (he : ∀ n, Le zero (e n)) (x y : FiniteRatio) (n : Nat) :
    Mem ((partialSum a n.succ y).sub (partialSum a n.succ x))
      ((point (y.sub x)).mul (enclosure b e ⟨x, y⟩ n)) :=
  let p := coefficients a n.succ
  have back : Equivalent (x.add (y.sub x)) y :=
    equivalent_trans (rationalRingLaws.add_comm _ _) (FiniteRatio.sub_add_cancel y x)
  RatioInterval.mem_congr
    (FiniteRatio.add_congr (RatioPolynomial.value_congr p back) (equivalent_refl _))
    (RatioPolynomial.increment_mem p (fun z hz =>
      RatioInterval.mem_congr (equivalent_symm (derivativeAt_coefficients h n z))
        (partialSum_mem_enclosure b he (RatioInterval.mem_of_same
          (And.intro (equivalent_refl x) back) hz) n)))

/-- If `b` are the coefficients of the termwise derivative of the series `a`, then for rational
`x, y` in `[-B, B]` the difference of the values of `a` at `y` and `x` overlaps `y - x` times the
value of `b` on `[x, y]`, at every order. -/
theorem overlap_difference {a b e e' : Nat → FiniteRatio} {B : FiniteRatio}
    (d : IsDerivative b a) (h : Bounds a e B) (h' : ∀ n, Le zero (e' n)) {x y : FiniteRatio}
    (hx : Le x.abs B) (hy : Le y.abs B) (n : Nat) :
    Overlap ((enclosure a e (point y) n).add (enclosure a e (point x) n).neg)
      ((point (y.sub x)).mul (enclosure b e' ⟨x, y⟩ n)) :=
  have size {z : FiniteRatio} (hz : Le z.abs B) : Le (magnitude (point z)) B :=
    FiniteRatio.max_le hz hz
  have inside {z : FiniteRatio} (hz : Le z.abs B) :
      Mem (partialSum a n.succ z) (enclosure a e (point z) n) :=
    partialSum_mem_enclosure_of_le h (size hz) (RatioInterval.mem_point z) (Nat.le_succ n)
  RatioInterval.overlap_of_mem
    (RatioInterval.ordered_add (ordered_enclosure h.nonneg _ n)
      ((RatioInterval.ordered_neg_iff _).mpr (ordered_enclosure h.nonneg _ n)))
    (RatioInterval.ordered_mul _ _)
    (RatioInterval.mem_add_of_ordered (ordered_enclosure h.nonneg _ n)
      ((RatioInterval.ordered_neg_iff _).mpr (ordered_enclosure h.nonneg _ n)) (inside hy)
      (RatioInterval.mem_neg_iff.mpr (inside hx)))
    (increment_mem_enclosure d h' x y n)

/-- A power series is a primitive of its termwise derivative, whatever the two domains, bounds and
tail bounds are. On a part of `D` outside `E` the derivative is read outside its domain, where the
values still overlap but no width is promised. -/
theorem primitive_streamExtension {a b : Nat → FiniteRatio} {A B : FiniteRatio}
    (d : IsDerivative b a) (t : TailBound a A) (s : TailBound b B) {D E : RatioInterval}
    (hD : Le (magnitude D) A) (hE : Le (magnitude E) B) :
    (streamExtension s E hE).Primitive (streamExtension t D hD).value D :=
  fun x y l g n =>
    have size (z : FiniteRatio) (hz : Inside (point z) D) : Le z.abs A :=
      have whole : Le (magnitude (point z)) (magnitude D) :=
        RatioInterval.magnitude_le_of_inside (RatioInterval.ordered_point z) hz
      FiniteRatio.le_trans (FiniteRatio.le_max_left z.abs z.abs) (FiniteRatio.le_trans whole hD)
    have hx : Le x.abs A := size x (And.intro g.left (FiniteRatio.le_trans l g.right))
    have hy : Le y.abs A := size y (And.intro (FiniteRatio.le_trans g.left l) g.right)
    have r : Overlap ((enclosure a t.error (point y) n).add (enclosure a t.error (point x) n).neg)
        ((point (y.sub x)).mul (enclosure b s.error ⟨x, y⟩ n)) :=
      overlap_difference d t.bounds s.bounds.nonneg hx hy n
    r

/-- The integral of a power series from `x` to `y` overlaps the difference of the values of every
series with that termwise derivative. -/
theorem integral_streamExtension {a b : Nat → FiniteRatio} {A B : FiniteRatio}
    (d : IsDerivative b a) (t : TailBound a A) (s : TailBound b B) {D : RatioInterval}
    (hD : Le (magnitude D) A) (hE : Le (magnitude D) B) {x y : FiniteRatio} (l : Le x y)
    (g : Inside ⟨x, y⟩ D) :
    RatioInterval.Sequence.Overlap ((streamExtension s D hE).integral x y)
      ((streamExtension t D hD).difference y x) :=
  (primitive_streamExtension d t s hD hE).overlap_integral l g

end Omega.PowerSeries
