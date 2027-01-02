/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.RatioFeatureKernel
public import OmegaMath.Arithmetic.RatioInterval.Ball
public import OmegaMath.Calculus.Functions.Taylor.SecondDifference

/-!
Omega original.

The Taylor formula and the central second difference in terms of ordinary derivatives. If each of
`F 0, …, F n` is a derivative of the one before, then `F 0 (x + h)` differs from the sum of
`F k (x) h ^ k / k!` over `k < n` by an element of `(h ^ n / n!) J` for every interval `J` that
contains the values of `F n` between `x` and `x + h`. The case `n = 3` is the jet of second order.
With four derivatives the second difference divided by `h²` differs from `F''(x)` by at most
`M h² / 12`, where `M` bounds the fourth derivative; the computed value of the fourth derivative at
an interval gives such an `M`.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open FiniteRatio (Le zero equivalent_refl)

/-- A product of a nonnegative rational number with a ball about zero is the ball with the scaled
radius. -/
theorem point_mul_ball {c M : FiniteRatio} (hc : Le zero c) (hM : Le zero M) :
    Same ((point c).mul (ball M)) (ball (c.mul M)) :=
  same_trans (point_mul_of_nonneg hc
      (FiniteRatio.le_trans (FiniteRatio.neg_nonpos hM) hM))
    (And.intro (FiniteRatio.mul_neg c M) (equivalent_refl _))

end Omega.RatioInterval

namespace Omega.Integral

open Omega.Polynomial (Variables prove e0 e1 e2)
open FiniteRatio (Le Lt Equivalent zero one natDiv equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Ordered Overlap Mem Same point ball inside_trans inside_refl same_symm
  same_trans same_refl)
open RatioPolynomial (ratios ratiosLaws intervalPow)
open JetSeq (factorial)

namespace StreamExtension

variable {D K : RatioInterval}

private theorem point_mul_point_mul (a b : FiniteRatio) (I : RatioInterval) :
    Same ((point a).mul ((point b).mul I)) ((point (a.mul b)).mul I) :=
  same_trans (same_symm (RatioInterval.mul_assoc _ _ _))
    (RatioInterval.mul_congr (point_mul_point a b) (same_refl I))

private theorem overlap_scale (c : FiniteRatio) {I J : RatioInterval} (h : Overlap I J) :
    Overlap ((point c).mul I) ((point c).mul J) :=
  RatioInterval.overlap_mul ((RatioInterval.overlap_self_iff _).mpr
    (RatioInterval.ordered_point c)) h

/-- The Taylor formula with ordinary derivatives. Let each of `F 0, …, F n` be a derivative of the
one before on `K`, let `x` and `x + h` lie in `K`, and let `J` contain the values of `F n` at the
rational points between `x` and `x + h`. Then `F 0 (x + h)` minus the sum of `F k (x) h ^ k / k!`
over `k < n` lies in `(h ^ n / n!) J`. -/
theorem Successive.overlap_taylorError {F : Nat → StreamExtension D} (n : Nat) (hK : Inside K D)
    (c : Successive F n K) {x h : FiniteRatio} (hx : Inside (point x) K)
    (hh : Inside (point (x.add h)) K) {J : RatioInterval}
    (g : ∀ y, Mem y ⟨x, x.add h⟩ → ∀ i, Overlap ((F n).value y i) J) (m : Nat) :
    Overlap (taylorError (divided F) n x h m)
      ((point ((ratios.pow h n).mul (natDiv Nat.one (factorial n)))).mul J) :=
  RatioInterval.overlap_congr (same_refl _) (point_mul_point_mul _ _ J)
    (StreamExtension.overlap_taylorError n hK (c.dividedDerivatives hK) hx hh
      (fun y hy i => overlap_scale (natDiv Nat.one (factorial n)) (g y hy i)) m)

/-! ### The jet of second order -/

/-- The value `F(x) + F'(x) h + F''(x) h² / 2` of the jet of second order at every level. -/
def jet (F : Nat → StreamExtension D) (x h : FiniteRatio) : Nat → RatioInterval := fun m =>
  (((F Nat.zero).value x m).add ((point h).mul ((F Nat.zero.succ).value x m))).add
    ((point (h.mul h).half).mul ((F Nat.zero.succ.succ).value x m))

private theorem taylorSum_jet (F : Nat → StreamExtension D) {x h : FiniteRatio}
    (hx : Inside (point x) D) (m : Nat) :
    Same (taylorSum (divided F) Nat.zero.succ.succ.succ m (point x) (point h)) (jet F x h m) :=
  have unit (k : Nat) {d : FiniteRatio}
      (e : Equivalent ((ratios.pow h k).mul (natDiv Nat.one (factorial k))) d) :
      Same ((((divided F k).map m).toFun (point x)).mul (intervalPow (point h) k))
        ((point d).mul ((F k).value x m)) :=
    same_trans (RatioInterval.mul_comm _ _)
      (same_trans (RatioInterval.mul_congr (intervalPow_point h k) (same_refl _))
        (same_trans (point_mul_point_mul _ _ _)
          (RatioInterval.mul_congr (RatioInterval.Sequence.point_congr e) (same_refl _))))
  have first : Same ((point zero).add (((divided F Nat.zero).map m).toFun (point x) |>.mul
      (intervalPow (point h) Nat.zero))) ((F Nat.zero).value x m) :=
    same_trans (And.intro (ratiosLaws.zero_add _) (ratiosLaws.zero_add _))
      (same_trans (unit Nat.zero (ratiosLaws.one_mul one))
        ((RatioInterval.one_mul_iff _).mpr ((F Nat.zero).ordered_value hx m)))
  RatioInterval.add_congr (RatioInterval.add_congr first
      (unit Nat.zero.succ (prove rationalRing rationalRingLaws
        (.cons h (Variables.nil rationalRing)) (.mul (.mul e0 .one) .one) e0 rfl)))
    (unit Nat.zero.succ.succ (FiniteRatio.mul_congr (prove rationalRing rationalRingLaws
      (.cons h (Variables.nil rationalRing)) (.mul e0 (.mul e0 .one)) (.mul e0 e0) rfl)
        (equivalent_refl _)))

/-- The jet of second order. Let `F 1`, `F 2` and `F 3` be the first three derivatives of `F 0` on
`K` and let `J` contain the values of `F 3` between `x` and `x + h`. Then `F 0 (x + h)` differs from
`F(x) + F'(x) h + F''(x) h² / 2` by an element of `(h³ / 3!) J`. -/
theorem Successive.overlap_sub_jet {F : Nat → StreamExtension D} (hK : Inside K D)
    (c : Successive F Nat.zero.succ.succ.succ K) {x h : FiniteRatio} (hx : Inside (point x) K)
    (hh : Inside (point (x.add h)) K) {J : RatioInterval}
    (g : ∀ y, Mem y ⟨x, x.add h⟩ → ∀ i, Overlap ((F Nat.zero.succ.succ.succ).value y i) J)
    (m : Nat) :
    Overlap (((F Nat.zero).value (x.add h) m).add (jet F x h m).neg)
      ((point ((h.mul (h.mul h)).mul (natDiv Nat.one (factorial Nat.zero.succ.succ.succ)))).mul
        J) :=
  have zeroth : Same ((divided F Nat.zero).value (x.add h) m) ((F Nat.zero).value (x.add h) m) :=
    (RatioInterval.one_mul_iff _).mpr ((F Nat.zero).ordered_value (inside_trans hh hK) m)
  RatioInterval.overlap_congr
    (RatioInterval.add_congr zeroth
      (RatioInterval.neg_congr (taylorSum_jet F (inside_trans hx hK) m)))
    (RatioInterval.mul_congr (RatioInterval.Sequence.point_congr (FiniteRatio.mul_congr
      (prove rationalRing rationalRingLaws (.cons h (Variables.nil rationalRing))
        (.mul e0 (.mul e0 (.mul e0 .one))) (.mul e0 (.mul e0 e0)) rfl) (equivalent_refl _)))
      (same_refl _))
    (c.overlap_taylorError Nat.zero.succ.succ.succ hK hx hh g m)

/-! ### Bounds by a number -/

/-- If the absolute value of `F n` is at most `M` at the rational points between `x` and `x + h`,
then `F 0 (x + h)` differs from the sum of `F k (x) h ^ k / k!` over `k < n` by at most
`|h ^ n| M / n!`. -/
theorem Successive.taylorError_ball {F : Nat → StreamExtension D} (n : Nat) (hK : Inside K D)
    (c : Successive F n K) {x h : FiniteRatio} (hx : Inside (point x) K)
    (hh : Inside (point (x.add h)) K) {M : FiniteRatio} (hM : Le zero M)
    (g : ∀ y, Mem y ⟨x, x.add h⟩ → ∀ i, Overlap ((F n).value y i) (ball M)) (m : Nat) :
    Overlap (taylorError (divided F) n x h m)
      (ball (((ratios.pow h n).abs.mul (natDiv Nat.one (factorial n))).mul M)) :=
  let p := ratios.pow h n
  let t := natDiv Nat.one (factorial n)
  have ht : Le zero t := FiniteRatio.natDiv_nonneg _ _
  RatioInterval.Sequence.overlap_mono (c.overlap_taylorError n hK hx hh g m) (inside_refl _)
    (RatioInterval.inside_ball (FiniteRatio.le_of_equivalent
      (equivalent_trans (RatioInterval.magnitude_mul _ _) (FiniteRatio.mul_congr
        (equivalent_trans (FiniteRatio.max_of_le (FiniteRatio.le_refl _))
          (equivalent_trans (FiniteRatio.abs_mul p t)
            (FiniteRatio.mul_congr (equivalent_refl _) (FiniteRatio.abs_of_nonneg ht))))
        (equivalent_trans (FiniteRatio.max_of_le (FiniteRatio.le_of_equivalent
            (FiniteRatio.abs_neg M))) (FiniteRatio.abs_of_nonneg hM))))))

/-! ### The central second difference -/

private theorem second_constant :
    Equivalent ((natDiv Nat.one (factorial Nat.zero.succ.succ)).add
      (natDiv Nat.one (factorial Nat.zero.succ.succ))) one := rfl

private theorem fourth_constant :
    Equivalent ((natDiv Nat.one (factorial Nat.zero.succ.succ.succ.succ)).add
      (natDiv Nat.one (factorial Nat.zero.succ.succ.succ.succ)))
      (natDiv Nat.one.succ (factorial Nat.zero.succ.succ.succ.succ)) := rfl

/-- The central second difference. Let `F 1, …, F 4` be the first four derivatives of `F 0` on `K`
and let `J` contain the values of `F 4` between `x - h` and `x + h`. For `h ≠ 0` the number
`(F(x + h) + F(x - h) - 2 F(x)) / h²` differs from `F''(x)` by an element of `(2 h² / 4!) J`. -/
theorem Successive.overlap_secondDifference {F : Nat → StreamExtension D} (hK : Inside K D)
    (c : Successive F Nat.zero.succ.succ.succ.succ K) {x h : FiniteRatio}
    (hh : Not (Equivalent h zero)) (hl : Inside (point (x.sub h)) K)
    (hu : Inside (point (x.add h)) K) {J : RatioInterval}
    (g : ∀ y, Mem y ⟨x.sub h, x.add h⟩ → ∀ i,
      Overlap ((F Nat.zero.succ.succ.succ.succ).value y i) J) (m : Nat) :
    Overlap (((point (h.mul h).inv).mul ((F Nat.zero).secondDifference x h m)).add
        ((F Nat.zero.succ.succ).value x m).neg)
      ((point ((h.mul h).mul (natDiv Nat.one.succ (factorial Nat.zero.succ.succ.succ.succ)))).mul
        J) :=
  let four := Nat.zero.succ.succ.succ.succ
  let t := natDiv Nat.one (factorial four)
  have mid : Inside (point x) K :=
    have o : Ordered K := FiniteRatio.le_trans hl.left hl.right
    (RatioInterval.mem_iff_of_ordered o).mp (RatioInterval.mem_of_between
      ((RatioInterval.mem_iff_of_ordered o).mpr hl) ((RatioInterval.mem_iff_of_ordered o).mpr hu)
      (mem_centre x h))
  have ix := inside_trans mid hK
  have oJ : Ordered J := ordered_of_overlap (F four) ix (g x (mem_centre x h))
  have zeroth {y : FiniteRatio} (hy : Inside (point y) D) :
      Same ((divided F Nat.zero).value y m) ((F Nat.zero).value y m) :=
    (RatioInterval.one_mul_iff _).mpr ((F Nat.zero).ordered_value hy m)
  have zx := zeroth ix
  have double {s r : FiniteRatio} (hs : Le zero s) (e : Equivalent (s.add s) r) {I : RatioInterval}
      (o : Ordered I) : Same (((point s).mul I).add ((point s).mul I)) ((point r).mul I) :=
    same_trans (same_symm (add_mul_of_nonneg (P := point s) (Q := point s) hs
      (RatioInterval.ordered_point s) hs (RatioInterval.ordered_point s) o))
      (RatioInterval.mul_congr (RatioInterval.Sequence.point_congr e) (same_refl I))
  have second : Same (((divided F Nat.zero.succ.succ).value x m).add
      ((divided F Nat.zero.succ.succ).value x m)) ((F Nat.zero.succ.succ).value x m) :=
    have o := (F Nat.zero.succ.succ).ordered_value ix m
    same_trans (double (FiniteRatio.natDiv_nonneg _ _) second_constant o)
      ((RatioInterval.one_mul_iff _).mpr o)
  RatioInterval.overlap_congr
    (RatioInterval.add_congr (RatioInterval.mul_congr (same_refl _)
        (RatioInterval.add_congr (RatioInterval.add_congr (zeroth (inside_trans hu hK))
          (zeroth (inside_trans hl hK))) (RatioInterval.neg_congr (RatioInterval.add_congr zx zx))))
      (RatioInterval.neg_congr second))
    (same_trans (RatioInterval.mul_congr (same_refl _)
        (double (FiniteRatio.natDiv_nonneg _ _) fourth_constant oJ)) (point_mul_point_mul _ _ J))
    (overlap_secondDifference_div hK (c.dividedDerivatives hK) hh hl hu
      (fun y hy i => overlap_scale t (g y hy i)) m)

/-- If the absolute value of the fourth derivative is at most `M` at the rational points between
`x - h` and `x + h`, then for `h ≠ 0` the number `(F(x + h) + F(x - h) - 2 F(x)) / h²` differs from
`F''(x)` by at most `2 h² M / 4!`, which is `h² M / 12`. -/
theorem Successive.secondDifference_ball {F : Nat → StreamExtension D} (hK : Inside K D)
    (c : Successive F Nat.zero.succ.succ.succ.succ K) {x h : FiniteRatio}
    (hh : Not (Equivalent h zero)) (hl : Inside (point (x.sub h)) K)
    (hu : Inside (point (x.add h)) K) {M : FiniteRatio} (hM : Le zero M)
    (g : ∀ y, Mem y ⟨x.sub h, x.add h⟩ → ∀ i,
      Overlap ((F Nat.zero.succ.succ.succ.succ).value y i) (ball M)) (m : Nat) :
    Overlap (((point (h.mul h).inv).mul ((F Nat.zero).secondDifference x h m)).add
        ((F Nat.zero.succ.succ).value x m).neg)
      (ball (((h.mul h).mul
        (natDiv Nat.one.succ (factorial Nat.zero.succ.succ.succ.succ))).mul M)) :=
  RatioInterval.overlap_congr (same_refl _)
    (RatioInterval.point_mul_ball
      (FiniteRatio.mul_nonneg (FiniteRatio.square_nonneg h) (FiniteRatio.natDiv_nonneg _ _)) hM)
    (c.overlap_secondDifference hK hh hl hu g m)

/-- The computed bound. If `L` in `K` contains `x - h` and `x + h`, then for `h ≠ 0` the number
`(F(x + h) + F(x - h) - 2 F(x)) / h²` differs from `F''(x)` by at most `h² M / 12`, where `M` is
the greatest absolute value of a number in the interval value of the fourth derivative at `L`, at
any level `i`. -/
theorem Successive.secondDifference_explicit {F : Nat → StreamExtension D} (hK : Inside K D)
    (c : Successive F Nat.zero.succ.succ.succ.succ K) {x h : FiniteRatio}
    (hh : Not (Equivalent h zero)) {L : RatioInterval} (hL : Inside L K)
    (hl : Inside (point (x.sub h)) L) (hu : Inside (point (x.add h)) L) (i m : Nat) :
    let M := (((F Nat.zero.succ.succ.succ.succ).map i).toFun L).magnitude
    Overlap (((point (h.mul h).inv).mul ((F Nat.zero).secondDifference x h m)).add
        ((F Nat.zero.succ.succ).value x m).neg)
      (ball (((h.mul h).mul
        (natDiv Nat.one.succ (factorial Nat.zero.succ.succ.succ.succ))).mul M)) :=
  have oL : Ordered L := FiniteRatio.le_trans hl.left hl.right
  c.secondDifference_ball hK hh (inside_trans hl hL) (inside_trans hu hL)
    (RatioInterval.magnitude_nonneg _) (fun _ hy j => RatioInterval.Sequence.overlap_mono
      (overlap_value_toFun _ ((RatioInterval.mem_iff_of_ordered oL).mp
        (RatioInterval.mem_of_between ((RatioInterval.mem_iff_of_ordered oL).mpr hl)
          ((RatioInterval.mem_iff_of_ordered oL).mpr hu) hy)) (inside_trans hL hK) j i)
      (inside_refl _) (RatioInterval.inside_ball (FiniteRatio.le_refl _))) m

end StreamExtension

end Omega.Integral
