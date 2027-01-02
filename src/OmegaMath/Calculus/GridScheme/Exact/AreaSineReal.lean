/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Exact.AreaSineLogarithm

/-!
Omega original.

The identities `arsinh r = log (r + √(1 + r²))` and `(exp u - exp (-u)) / 2 = r` for
`u = arsinh r` at real numbers `r` between `-1` and `1`. The logarithm, the square root and the
exponential function may be taken on any intervals that meet their arguments. For the solution
`v = arsinh (e⁻ᵗ cos x)` of the curvature flow this gives `(exp v - exp (-v)) / 2 = e⁻ᵗ cos x`.
-/

noncomputable section

@[expose] public section

namespace Omega.Logarithm

open FiniteRatio (Le Lt zero)
open RatioInterval (Ordered Overlap inside_refl)
open RatioInterval.Sequence (RealNumber overlap_trans_of_convergent)
open RatioInterval.Sequence.RealNumber (Equal)
open Integral
open Integral.StreamExtension
open PowerSeries (exp)

variable {D E : RatioInterval}

/-- The values of the logarithm at equal real numbers are equal, whatever the two domains are. -/
theorem atReal_log_congr (h : Lt zero D.lower) (k : Lt zero E.lower) (oD : Ordered D)
    (oE : Ordered E) {r s : RealNumber} (e : Equal r s) (i : ∀ n, Overlap (r.val n) D)
    (j : ∀ n, Overlap (s.val n) E) : Equal ((log D h).atReal oD r) ((log E k).atReal oE s) :=
  atReal_of_overlap oD oE (fun _ _ oI oJ i j g n => overlap_log h k oI oJ i j g n n) e i j

/-- If the real number `u` is the logarithm of `t`, then `exp u = t`. -/
theorem atReal_exp_log (h : Lt zero D.lower) (oD : Ordered D) (oE : Ordered E) {t u : RealNumber}
    (ht : ∀ n, Overlap (t.val n) D) (e : Equal u ((log D h).atReal oD t))
    (hu : ∀ n, Overlap (u.val n) E) : Equal ((exp E).atReal oE u) t :=
  let L := log D h
  have ct := isDyadic_clamped (D := D) t.property
  have cu := isDyadic_clamped (D := E) u.property
  have it := clamped_inside oD t.val
  have iu := clamped_inside oE u.val
  have near : RatioInterval.Sequence.Overlap (clamped E u.val) (L.along (clamped D t.val)) :=
    overlap_trans_of_convergent cu.nested u.property.convergent
      (L.nested_along ct.ordered ct.nested it) (overlap_clamped_self u.property.ordered hu)
      (overlap_trans_of_convergent u.property.nested (L.atReal oD t).property.convergent
        (L.nested_along ct.ordered ct.nested it) e
        (RatioInterval.Sequence.overlap_symm (L.overlap_atReal oD t)))
  overlap_trans_of_convergent ((exp E).atReal oE u).property.nested ct.convergent
    t.property.nested
    (overlap_trans_of_convergent ((exp E).atReal oE u).property.nested
      ((exp E).convergent_along cu.convergent iu) ct.nested
      (RatioInterval.Sequence.overlap_symm ((exp E).overlap_atReal oE u))
      (exp_log h ct.convergent it cu.ordered cu.nested iu near))
    (overlap_clamped_self t.property.ordered ht)

end Omega.Logarithm

namespace Omega.PowerSeries

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le zero one)
open RatioInterval (Inside Ordered Overlap ball point inside_trans inside_refl)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber (Equal ring ringLaws)
open Integral (StreamExtension)
open Integral.StreamExtension
open GridScheme (le_of_certificate)

variable {D E : RatioInterval}

/-- The values of the exponential function at equal real numbers are equal, whatever the two domains
are. -/
theorem atReal_exp_congr (oD : Ordered D) (oE : Ordered E) {r s : RealNumber} (e : Equal r s)
    (i : ∀ n, Overlap (r.val n) D) (j : ∀ n, Overlap (s.val n) E) :
    Equal ((exp D).atReal oD r) ((exp E).atReal oE s) :=
  atReal_of_overlap oD oE (fun _ _ _ _ _ _ g n => overlap_exp D E g n) e i j

private theorem inside_ball_neg {M x : FiniteRatio} (h : Inside (point x) (ball M)) :
    Inside (point x.neg) (ball M) :=
  And.intro (le_of_certificate h.right (prove rationalRing rationalRingLaws (.cons M (.cons x
      (Variables.nil rationalRing))) (.add (.neg e0) e0) (.add (.neg e1) e1) rfl))
      (le_of_certificate h.left (prove rationalRing rationalRingLaws (.cons x (.cons M
      (Variables.nil rationalRing))) (.add (.neg e0) e0) (.add e1 (.neg e1)) rfl))

private theorem neg_staysIn (M : FiniteRatio) :
    (identity (ball M)).neg.StaysIn (ball M) (ball M) := fun _ hx _ =>
  have i := inside_ball_neg hx
  And.intro i.right i.left

private theorem exp_neg_agree (M : FiniteRatio) (q : Ordered (ball M) → Ordered (ball M)) :
    ((exp (ball M)).mul ((exp (ball M)).compose (identity (ball M)).neg q)).Agree
      (constant (ball M) one) (ball M) :=
  let K := ball M
  let I := (identity K).neg
  fun x hx =>
    have hy := inside_ball_neg hx
    have c := (exp K).convergent_value hx
    have cy := (exp K).convergent_value hy
    RatioInterval.Sequence.overlap_trans_of_convergent
      (((exp K).mul ((exp K).compose I q)).nested_value hx) (c.mul cy)
      (RatioInterval.Sequence.convergent_const one).nested
      (fun n => RatioInterval.overlap_mul ((RatioInterval.overlap_self_iff _).mpr (c.ordered n))
        ((exp K).overlap_compose I q (inside_refl K) (neg_staysIn M) hx
          (RatioInterval.Sequence.convergent_const x.neg) (fun _ => hy)
          (fun _ => (RatioInterval.overlap_self_iff _).mpr (FiniteRatio.le_refl _)) n))
      (RatioInterval.Sequence.overlap_symm (exp_mul_exp_neg hx hy))

/-- `exp u exp (-u) = 1` for real numbers `u`, whatever the two domains are. -/
theorem atReal_exp_mul_exp_neg (oD : Ordered D) (oE : Ordered E) {u : RealNumber}
    (i : ∀ n, Overlap (u.val n) D) (j : ∀ n, Overlap ((ring.neg u).val n) E) :
    Equal (ring.mul ((exp D).atReal oD u) ((exp E).atReal oE (ring.neg u))) ring.one :=
  let M := (u.val Nat.zero).magnitude
  let K := ball M
  let I := (identity K).neg
  have inK (n : Nat) : Inside (u.val n) K :=
    inside_trans (u.property.nested _ n (Nat.zero_le n)) (RatioInterval.inside_ball
        (FiniteRatio.le_refl _))
  have meets (n : Nat) : Overlap (u.val n) K :=
    RatioInterval.overlap_of_inside (u.property.ordered n) (inside_refl _) (inK n)
  have oK : Ordered K := domain_ordered (u.property.ordered Nat.zero) (inK Nat.zero)
  have negative : Equal (I.atReal oK u) (ring.neg u) :=
    ringLaws.trans (atReal_neg (identity K) oK u) (ringLaws.neg_congr (atReal_identity oK meets))
  have meets' (n : Nat) : Overlap ((I.atReal oK u).val n) K :=
    atReal_staysIn oK (neg_staysIn M) u n
  ringLaws.trans (ringLaws.mul_congr (atReal_exp_congr oD oK (ringLaws.refl u) i meets)
      (ringLaws.trans (atReal_exp_congr oE oK (ringLaws.symm negative) j meets')
        (ringLaws.symm (atReal_compose (exp K) oK I oK (q := fun h => h) u))))
    (ringLaws.trans (ringLaws.symm (atReal_mul (exp K) ((exp K).compose I (fun h => h)) oK u))
      (ringLaws.trans (atReal_congr oK (exp_neg_agree M (fun h => h)) (ringLaws.refl u))
        (atReal_constant one oK u)))

end Omega.PowerSeries

namespace Omega.AreaSine

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one)
open RatioInterval (Inside Ordered Overlap inside_refl)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber (Equal ring ringLaws ofRatio ofRatio_isHom)
open Integral (StreamExtension)
open Integral.StreamExtension
open GridScheme (eqv_of_sum le_of_certificate areaSineReal)
open Arctangent (root denominator denominatorRange ordered_denominatorRange)
open SquareRoot (sqrt)
open PowerSeries (exp)
open Logarithm (log)

variable {E J G G' : RatioInterval} {r : RealNumber}

/-! ### The logarithmic formula at real numbers -/

private theorem one_add_square (h : ∀ n, Overlap (r.val n) symmetricUnit) :
    Equal ((denominator symmetricUnit).atReal ordered_symmetricUnit r) (ring.add ring.one (ring.mul
        r r)) :=
  let U := symmetricUnit
  let o := ordered_symmetricUnit
  let I := identity U
  have id : Equal (I.atReal o r) r := atReal_identity o h
  ringLaws.trans (atReal_add (constant U one) (I.mul I) o r)
    (ringLaws.add_congr (atReal_constant one o r)
      (ringLaws.trans (atReal_mul I I o r) (ringLaws.mul_congr id id)))

/-- For `r` between `-1` and `1` the number `1 + r²` meets the interval `denominatorRange`, whose
lower end is one. -/
theorem overlap_denominatorRange (h : ∀ n, Overlap (r.val n) symmetricUnit) (n : Nat) :
    Overlap ((ring.add ring.one (ring.mul r r)).val n) (denominatorRange symmetricUnit) :=
  RatioInterval.Sequence.overlap_trans_of_convergent (K := fun _ => denominatorRange symmetricUnit)
    (ring.add ring.one (ring.mul r r)).property.nested
    ((denominator symmetricUnit).atReal ordered_symmetricUnit r).property.convergent
    (fun _ _ _ => inside_refl _) (ringLaws.symm (one_add_square h))
    (atReal_staysIn ordered_symmetricUnit (Arctangent.staysIn_denominatorRange symmetricUnit) r) n

private theorem root_atReal (hE : Le zero E.lower) (oE : Ordered E)
    (h : ∀ n, Overlap (r.val n) symmetricUnit) (e : ∀ n, Overlap ((ring.add ring.one (ring.mul r
        r)).val n) E) :
    Equal ((root symmetricUnit).atReal ordered_symmetricUnit r)
      ((sqrt E hE).atReal oE (ring.add ring.one (ring.mul r r))) :=
  let B := denominatorRange symmetricUnit
  have oB : Ordered B := ordered_denominatorRange symmetricUnit
  have hB : Le zero B.lower := FiniteRatio.le_of_lt FiniteRatio.zero_lt_one
  ringLaws.trans (atReal_compose (sqrt B hB) oB (denominator symmetricUnit)
      ordered_symmetricUnit (q := fun _ => oB) r)
    (atReal_of_overlap oB oE
      (fun _ _ oI oJ i j g n => SquareRoot.overlap_sqrt hB hE oI oJ i j g n n) (one_add_square h)
      (atReal_staysIn ordered_symmetricUnit (Arctangent.staysIn_denominatorRange symmetricUnit) r)
      e)

private theorem rootSum_atReal (h : ∀ n, Overlap (r.val n) symmetricUnit) :
    Equal ((rootSum symmetricUnit).atReal ordered_symmetricUnit r)
      (ring.add r ((root symmetricUnit).atReal ordered_symmetricUnit r)) :=
  ringLaws.trans (atReal_add (identity symmetricUnit) (root symmetricUnit) ordered_symmetricUnit r)
    (ringLaws.add_congr (atReal_identity ordered_symmetricUnit h) (ringLaws.refl _))

/-- For `r` between `-1` and `1` the number `r + √(1 + r²)` meets the interval `sumRange`, whose
lower end is positive. -/
theorem overlap_sumRange (hE : Le zero E.lower) (oE : Ordered E)
    (h : ∀ n, Overlap (r.val n) symmetricUnit) (e : ∀ n, Overlap ((ring.add ring.one (ring.mul r
        r)).val n) E)
    (n : Nat) :
    Overlap ((ring.add r ((sqrt E hE).atReal oE (ring.add ring.one (ring.mul r r)))).val n)
        (sumRange symmetricUnit) :=
  RatioInterval.Sequence.overlap_trans_of_convergent (K := fun _ => sumRange symmetricUnit)
    (ring.add r ((sqrt E hE).atReal oE (ring.add ring.one (ring.mul r r)))).property.nested
    ((rootSum symmetricUnit).atReal ordered_symmetricUnit r).property.convergent
    (fun _ _ _ => inside_refl _)
    (ringLaws.symm (ringLaws.trans (rootSum_atReal h)
      (ringLaws.add_congr (ringLaws.refl r) (root_atReal hE oE h e))))
    (atReal_staysIn ordered_symmetricUnit (rootSum_staysIn symmetricUnit) r) n

private theorem areaSineReal_eq_log_rootSum (r : RealNumber) :
    Equal (areaSineReal r) ((log (sumRange symmetricUnit) (sumRange_pos symmetricUnit)).atReal
      (ordered_sumRange symmetricUnit)
      ((rootSum symmetricUnit).atReal ordered_symmetricUnit r)) :=
  ringLaws.trans (atReal_congr ordered_symmetricUnit areaSine_agree_logRoot (ringLaws.refl r))
    (atReal_compose _ (ordered_sumRange symmetricUnit) (rootSum symmetricUnit)
      ordered_symmetricUnit r)

/-- **The logarithmic formula.** `arsinh r = log (r + √(1 + r²))` for real numbers `r` between `-1`
and `1`. The square root may be taken on any interval `E` without negative numbers that meets
`1 + r²`, the logarithm on any interval `J` of positive numbers that meets `r + √(1 + r²)`. -/
theorem areaSineReal_eq_log (hE : Le zero E.lower) (oE : Ordered E) (hJ : Lt zero J.lower)
    (oJ : Ordered J) (h : ∀ n, Overlap (r.val n) symmetricUnit)
    (e : ∀ n, Overlap ((ring.add ring.one (ring.mul r r)).val n) E)
    (j : ∀ n, Overlap ((ring.add r ((sqrt E hE).atReal oE (ring.add ring.one (ring.mul r r)))).val
        n) J) :
    Equal (areaSineReal r)
      ((log J hJ).atReal oJ (ring.add r ((sqrt E hE).atReal oE (ring.add ring.one (ring.mul r r)))))
          :=
  ringLaws.trans (areaSineReal_eq_log_rootSum r)
    (Logarithm.atReal_log_congr _ hJ _ oJ
      (ringLaws.trans (rootSum_atReal h)
        (ringLaws.add_congr (ringLaws.refl r) (root_atReal hE oE h e)))
      (atReal_staysIn ordered_symmetricUnit (rootSum_staysIn symmetricUnit) r) j)

/-! ### The inverse function -/

private theorem overlap_ball_neg {I : RatioInterval} {M : FiniteRatio}
    (b : Overlap I (RatioInterval.ball M)) : Overlap I.neg (RatioInterval.ball M) :=
  let l := I.lower
  let u := I.upper
  And.intro (le_of_certificate b.right (prove rationalRing rationalRingLaws (.cons u (.cons M
      (Variables.nil rationalRing))) (.add (.neg e0) e0) (.add e1 (.neg e1)) rfl))
      (le_of_certificate b.left (prove rationalRing rationalRingLaws (.cons M (.cons l
      (Variables.nil rationalRing))) (.add (.neg e0) e0) (.add (.neg e1) e1) rfl))

/-- The number `arsinh r` meets the interval that is symmetric to zero and has the computed bound of
`areaSine` as its upper end. -/
theorem overlap_ball_bound (r : RealNumber) (n : Nat) :
    Overlap ((areaSineReal r).val n) (RatioInterval.ball areaSine.bound) :=
  areaSine.atReal_bound ordered_symmetricUnit r n

/-- The number `-arsinh r` meets the same interval. -/
theorem overlap_ball_bound_neg (r : RealNumber) (n : Nat) :
    Overlap ((ring.neg (areaSineReal r)).val n) (RatioInterval.ball areaSine.bound) :=
  overlap_ball_neg (overlap_ball_bound r n)

/-- **The function `areaSine` is the inverse of the hyperbolic sine.** For real numbers `r` between
`-1` and `1` and `u = arsinh r` we have `(exp u - exp (-u)) / 2 = r`. The exponential function may
be taken on any intervals that meet `u` and `-u`. -/
theorem sinh_areaSineReal (oG : Ordered G) (oG' : Ordered G')
    (h : ∀ n, Overlap (r.val n) symmetricUnit) (g : ∀ n, Overlap ((areaSineReal r).val n) G)
    (g' : ∀ n, Overlap ((ring.neg (areaSineReal r)).val n) G') :
    Equal (ring.mul (ofRatio one.half) (ring.sub ((exp G).atReal oG (areaSineReal r))
        ((exp G').atReal oG' (ring.neg (areaSineReal r))))) r :=
  let o := ordered_symmetricUnit
  let a := (exp G).atReal oG (areaSineReal r)
  let b := (exp G').atReal oG' (ring.neg (areaSineReal r))
  let s := (root symmetricUnit).atReal o r
  let H := one.half
  have sum : Equal a (ring.add r s) :=
    ringLaws.trans (Logarithm.atReal_exp_log (sumRange_pos symmetricUnit)
        (ordered_sumRange symmetricUnit) oG
        (atReal_staysIn o (rootSum_staysIn symmetricUnit) r) (areaSineReal_eq_log_rootSum r) g)
      (rootSum_atReal h)
  have unit : Equal (ring.mul a b) ring.one := PowerSeries.atReal_exp_mul_exp_neg oG oG' g g'
  have agree : ((root symmetricUnit).mul (root symmetricUnit)).Agree (denominator symmetricUnit)
      symmetricUnit := fun _ hx => Arctangent.root_mul_self hx
  have square : Equal (ring.mul s s) (ring.add ring.one (ring.mul r r)) :=
    ringLaws.trans (ringLaws.symm (atReal_mul (root symmetricUnit) (root symmetricUnit) o r))
      (ringLaws.trans (atReal_congr o agree (ringLaws.refl r))
        (one_add_square h))
  have inverse : Equal (ring.mul (ring.sub s r) a) ring.one :=
    eqv_of_sum ringLaws (ringLaws.add_congr (ringLaws.mul_congr (ringLaws.refl (ring.sub s r)) sum)
        square) (prove ring ringLaws (.cons s (.cons r (.cons a (Variables.nil ring))))
        (.add (.mul (.sub e0 e1) e2) (.add (.mul (.sub e0 e1) (.add e1 e0)) (.add .one (.mul e1
        e1)))) (.add .one (.add (.mul (.sub e0 e1) e2) (.mul e0 e0))) rfl)
  have difference : Equal b (ring.sub s r) :=
    eqv_of_sum ringLaws (ringLaws.add_congr (ringLaws.mul_congr (ringLaws.refl (ring.sub s r)) unit)
        (ringLaws.mul_congr (ringLaws.refl b) (ringLaws.symm inverse))) (prove ring ringLaws (.cons
        b (.cons s (.cons r (.cons a (Variables.nil ring))))) (.add e0 (.add (.mul (.sub e1 e2)
        .one) (.mul e0 (.mul (.sub e1 e2) e3)))) (.add (.sub e1 e2) (.add (.mul (.sub e1 e2)
        (.mul e3 e0)) (.mul e0 .one))) rfl)
  have halves : Equal (ring.add (ofRatio H) (ofRatio H)) ring.one :=
    ringLaws.trans (ringLaws.symm (ofRatio_isHom.map_add H H))
      (ofRatio_isHom.congr (FiniteRatio.half_add_half one))
  (eqv_of_sum ringLaws (ringLaws.add_congr (ringLaws.mul_congr (ringLaws.refl (ofRatio H)) sum)
      (ringLaws.add_congr (ringLaws.mul_congr (ringLaws.refl (ofRatio H)) (ringLaws.symm
      difference)) (ringLaws.mul_congr halves (ringLaws.refl r)))) (prove ring ringLaws (.cons
      (ofRatio H) (.cons a (.cons b (.cons r (.cons s (Variables.nil ring)))))) (.add (.mul e0
      (.sub e1 e2)) (.add (.mul e0 (.add e3 e4)) (.add (.mul e0 e2) (.mul .one e3)))) (.add e3
      (.add (.mul e0 e1) (.add (.mul e0 (.sub e4 e3)) (.mul (.add e0 e0) e3)))) rfl))

end Omega.AreaSine

namespace Omega.GridScheme

open FiniteRatio (Le Lt zero one)
open RatioInterval (Ordered Overlap)
open RatioInterval.Sequence.RealNumber (Equal ring ringLaws ofRatio)
open Integral.StreamExtension
open SquareRoot (sqrt)
open PowerSeries (exp)
open Logarithm (log)

variable {E J G G' : RatioInterval} {t : FiniteRatio}

private theorem overlap_wave (ht : Le zero t) (x : FiniteRatio) (n : Nat) :
    Overlap ((cosineWave t.neg x).val n) AreaSine.symmetricUnit :=
  overlap_symmetricUnit (cosineWave_bound (FiniteRatio.neg_le_neg ht) x) n

/-- **The solution is a logarithm.** For `t ≥ 0` the solution `arsinh w` with `w = e⁻ᵗ cos x` is
`log (w + √(1 + w²))`. -/
theorem cosineFlow_eq_log (ht : Le zero t) (x : FiniteRatio) (hE : Le zero E.lower)
    (oE : Ordered E) (hJ : Lt zero J.lower) (oJ : Ordered J)
    (e : ∀ n, Overlap ((ring.add ring.one (ring.mul (cosineWave t.neg x) (cosineWave t.neg x))).val
        n) E)
    (j : ∀ n, Overlap ((ring.add (cosineWave t.neg x) ((sqrt E hE).atReal oE (ring.add ring.one
        (ring.mul (cosineWave t.neg x) (cosineWave t.neg x))))).val n) J) :
    Equal (cosineFlow t x) ((log J hJ).atReal oJ (ring.add (cosineWave t.neg x) ((sqrt E hE).atReal
        oE (ring.add ring.one (ring.mul (cosineWave t.neg x) (cosineWave t.neg x)))))) :=
  AreaSine.areaSineReal_eq_log hE oE hJ oJ (overlap_wave ht x) e j

/-- For `t ≥ 0` the solution `v` satisfies `(exp v - exp (-v)) / 2 = e⁻ᵗ cos x`. -/
theorem sinh_cosineFlow (ht : Le zero t) (x : FiniteRatio) (oG : Ordered G) (oG' : Ordered G')
    (g : ∀ n, Overlap ((cosineFlow t x).val n) G)
    (g' : ∀ n, Overlap ((ring.neg (cosineFlow t x)).val n) G') :
    Equal (ring.mul (ofRatio one.half) (ring.sub ((exp G).atReal oG (cosineFlow t x))
        ((exp G').atReal oG' (ring.neg (cosineFlow t x)))))
      (ring.mul (expReal (t.neg)) (cosReal x)) :=
  AreaSine.sinh_areaSineReal oG oG' (overlap_wave ht x) g g'

end Omega.GridScheme
