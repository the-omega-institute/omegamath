/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Taylor.Formula

/-!
Omega original.

Further forms of the Taylor formula for stream functions. The error of the Taylor polynomial is an
integral. It lies in `h ^ n J` for all `x` and `x + h` in an interval of positive length exactly
when `J` contains all values of the divided derivative of order `n` there. The map of this
derivative at any level of refinement, read at an interval that contains `x` and `x + h`, is such
a `J`, which gives a computed enclosure of the value at `x + h` for rational points and for
intervals of points and steps.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open FiniteRatio (one)
open RatioInterval (Inside Ordered inside_refl)

/-- The endpoints of an interval power are in order. -/
theorem ordered_intervalPow (H : RatioInterval) (n : Nat) : Ordered (intervalPow H n) :=
  Nat.casesOn (motive := fun n => Ordered (intervalPow H n)) n (RatioInterval.ordered_point one)
    (fun _ => RatioInterval.ordered_mul _ _)

/-- Interval powers are monotone. -/
theorem intervalPow_inside {H H' : RatioInterval} (o : Ordered H) (h : Inside H H') (n : Nat) :
    Inside (intervalPow H n) (intervalPow H' n) :=
  Nat.rec (motive := fun n => Inside (intervalPow H n) (intervalPow H' n)) (inside_refl _)
    (fun n ih => RatioInterval.mul_inside o (ordered_intervalPow H n) h ih) n

end Omega.RatioPolynomial

namespace Omega.Integral

open Omega.Polynomial (Variables prove e0 e1)
open FiniteRatio (Le Lt Equivalent zero one dyadic equivalent_refl equivalent_symm)
open RatioInterval (Inside Ordered Overlap Mem Same point inside_trans inside_refl same_symm
  same_trans same_refl)
open RatioInterval.Sequence (Convergent Nested left_inside right_inside)
open RatioPolynomial (ratios ratiosLaws intervalPow ordered_intervalPow intervalPow_inside)

namespace StreamExtension

variable {D K : RatioInterval}

/-! ### The error as an integral -/

private theorem overlap_error_enclosure {G : Nat → StreamExtension D} {n : Nat} (hK : Inside K D)
    (c : DividedDerivatives G n.succ K) {x h : FiniteRatio} (hx : Inside (point x) K)
    (hh : Inside (point (x.add h)) K) (l : Le x (x.add h)) :
    RatioInterval.Sequence.Overlap (((G n.succ).mul (weight D (x.add h) n.succ)).enclosure x
      (x.add h)) (taylorError G n.succ x h) :=
  let S := centred G (x.add h) n.succ
  have i : Inside ⟨x, x.add h⟩ K := And.intro hx.left hh.right
  have ix := inside_trans hx hK
  have ih := inside_trans hh hK
  RatioInterval.Sequence.overlap_trans_of_convergent
    (nested_enclosure _ l (inside_trans i hK))
    ((S.convergent_value ih).add (S.convergent_value ix).neg)
    (convergent_taylorError G n.succ ix ih).nested
    (fun m => overlap_primitive_levels _ l (inside_trans i hK)
      (fun _ hz => S.convergent_value (inside_trans hz (inside_trans i hK)))
      ((primitive_centred hK c (x.add h)).restrict i) m m m)
    (RatioInterval.Sequence.overlap_symm (overlap_taylorError_centred G n ix ih))

/-- For `h ≥ 0` and `n > 0` the error of the Taylor polynomial with terms below order `n` is the
integral of `G n (y) n (x + h - y) ^ (n - 1)` over `y` from `x` to `x + h`. -/
theorem overlap_taylorError_integral {G : Nat → StreamExtension D} (n : Nat) (hK : Inside K D)
    (c : DividedDerivatives G n.succ K) {x h : FiniteRatio} (hx : Inside (point x) K)
    (hh : Inside (point (x.add h)) K) (l : Le x (x.add h)) :
    RatioInterval.Sequence.Overlap (taylorError G n.succ x h)
      (((G n.succ).mul (weight D (x.add h) n.succ)).integral x (x.add h)) :=
  RatioInterval.Sequence.overlap_symm (overlap_integral _ l
    (inside_trans (And.intro hx.left hh.right) hK)
    (convergent_taylorError G n.succ (inside_trans hx hK) (inside_trans hh hK)).nested
    (overlap_error_enclosure hK c hx hh l) (fun m => m))

/-- For `h ≤ 0` and `n > 0` the error of the Taylor polynomial with terms below order `n` is minus
the integral of `G n (y) n (x + h - y) ^ (n - 1)` over `y` from `x + h` to `x`. -/
theorem overlap_taylorError_integral_neg {G : Nat → StreamExtension D} (n : Nat) (hK : Inside K D)
    (c : DividedDerivatives G n.succ K) {x h : FiniteRatio} (hx : Inside (point x) K)
    (hh : Inside (point (x.add h)) K) (l : Le (x.add h) x) :
    RatioInterval.Sequence.Overlap (taylorError G n.succ x h)
      (RatioInterval.Sequence.neg
        (((G n.succ).mul (weight D (x.add h) n.succ)).integral (x.add h) x)) :=
  let S := centred G (x.add h) n.succ
  let F := (G n.succ).mul (weight D (x.add h) n.succ)
  have i : Inside ⟨x.add h, x⟩ K := And.intro hh.left hx.right
  have iD := inside_trans i hK
  have ix := inside_trans hx hK
  have ih := inside_trans hh hK
  have flip (I J : RatioInterval) : Same (I.add J.neg).neg (J.add I.neg) :=
    same_trans (RatioInterval.neg_add _ _) (same_trans (RatioInterval.add_comm _ _)
      (RatioInterval.add_congr (RatioInterval.neg_neg _) (same_refl _)))
  have cF : ∀ m, Overlap (F.enclosure (x.add h) x m)
      ((S.value x m).add (S.value (x.add h) m).neg) :=
    fun m => overlap_primitive_levels F l iD
      (fun _ hz => S.convergent_value (inside_trans hz iD))
      ((primitive_centred hK c (x.add h)).restrict i) m m m
  have cI : RatioInterval.Sequence.Overlap (F.integral (x.add h) x)
      (RatioInterval.Sequence.add (S.value x) (RatioInterval.Sequence.neg (S.value (x.add h)))) :=
    F.overlap_integral l iD ((S.convergent_value ix).add (S.convergent_value ih).neg).nested cF
      (fun m => m)
  RatioInterval.Sequence.overlap_trans_of_convergent
    (convergent_taylorError G n.succ ix ih).nested
    ((S.convergent_value ih).add (S.convergent_value ix).neg)
    (F.isDyadic_integral l iD).convergent.neg.nested
    (overlap_taylorError_centred G n ix ih)
    (fun m => RatioInterval.overlap_congr (flip _ _) (same_refl _)
      (RatioInterval.overlap_neg_iff.mpr (RatioInterval.overlap_symm (cI m))))

/-! ### Computed enclosures -/

/-- The value at a rational point of an interval overlaps the map at this interval, for any two
levels of refinement. -/
theorem overlap_value_toFun (F : StreamExtension D) {x : FiniteRatio} {I : RatioInterval}
    (hx : Inside (point x) I) (hI : Inside I D) (i m : Nat) :
    Overlap (F.value x i) ((F.map m).toFun I) :=
  have px := RatioInterval.ordered_point x
  RatioInterval.overlap_of_inside ((F.map (Nat.max i m)).ordered _ px (inside_trans hx hI))
    (F.inside_map (Nat.le_max_left i m) px (inside_refl _) (inside_trans hx hI))
    (F.inside_map (Nat.le_max_right i m) px hx hI)

/-- The error of the Taylor polynomial lies in `h ^ n` times the value of the map of the divided
derivative of order `n`, at any level `i`, at any interval in `K` that contains `x` and
`x + h`. -/
theorem overlap_taylorError_toFun {G : Nat → StreamExtension D} (n : Nat) (hK : Inside K D)
    (c : DividedDerivatives G n K) {x h : FiniteRatio} {L : RatioInterval} (oL : Ordered L)
    (hL : Inside L K) (hx : Inside (point x) L) (hh : Inside (point (x.add h)) L) (i m : Nat) :
    Overlap (taylorError G n x h m)
      ((point (ratios.pow h n)).mul (((G n).map i).toFun L)) :=
  overlap_taylorError n hK c (inside_trans hx hL) (inside_trans hh hL)
    (fun _ hy j => overlap_value_toFun (G n)
      ((RatioInterval.mem_iff_of_ordered oL).mp (RatioInterval.mem_of_between
        ((RatioInterval.mem_iff_of_ordered oL).mpr hx)
        ((RatioInterval.mem_iff_of_ordered oL).mpr hh) hy)) (inside_trans hL hK) j i) m

/-- The endpoints of an interval Taylor polynomial are in order. -/
theorem ordered_taylorSum (G : Nat → StreamExtension D) (n m : Nat) (I H : RatioInterval) :
    Ordered (taylorSum G n m I H) :=
  Nat.rec (motive := fun n => Ordered (taylorSum G n m I H)) (RatioInterval.ordered_point zero)
    (fun _ ih => RatioInterval.ordered_add ih (RatioInterval.ordered_mul _ _)) n

/-- Interval Taylor polynomials are monotone in the interval of centres and the interval of
steps. -/
theorem taylorSum_inside (G : Nat → StreamExtension D) (n m : Nat) {I I' H H' : RatioInterval}
    (oI : Ordered I) (oH : Ordered H) (hI : Inside I I') (hH : Inside H H')
    (hD : Inside I' D) : Inside (taylorSum G n m I H) (taylorSum G n m I' H') :=
  Nat.rec (motive := fun n => Inside (taylorSum G n m I H) (taylorSum G n m I' H'))
    (inside_refl _)
    (fun k ih => RatioInterval.inside_add ih (RatioInterval.mul_inside
      (((G k).map m).ordered I oI (inside_trans hI hD)) (ordered_intervalPow H k)
      (((G k).map m).inside I I' oI hI hD) (intervalPow_inside oH hH k))) n

private theorem overlap_of_sub {A T R : RatioInterval} (h : Overlap (A.add T.neg) R) :
    Overlap A (T.add R) :=
  And.intro (FiniteRatio.sub_le_iff_le_add.mp h.left) (FiniteRatio.le_sub_iff_add_le.mp h.right)

/-- The Taylor formula for an interval `I` of points and an interval `H` of steps. If `L` in `K`
contains `I` and `I + H`, then at every level the value of `G 0` at `I + H` overlaps the interval
Taylor polynomial with terms below order `n` plus `H ^ n` times the value of `G n` at `L`, read at
any level `i`. -/
theorem overlap_toFun_add {G : Nat → StreamExtension D} (n : Nat) (hK : Inside K D)
    (c : DividedDerivatives G n K) {I H L : RatioInterval} (oI : Ordered I) (oH : Ordered H)
    (oL : Ordered L) (hL : Inside L K) (hI : Inside I L) (hH : Inside (I.add H) L) (i m : Nat) :
    Overlap (((G Nat.zero).map m).toFun (I.add H))
      ((taylorSum G n m I H).add ((intervalPow H n).mul (((G n).map i).toFun L))) :=
  have iI : Inside (point I.lower) I := left_inside oI
  have iH : Inside (point H.lower) H := left_inside oH
  have iS : Inside (point (I.lower.add H.lower)) (I.add H) :=
    left_inside (RatioInterval.ordered_add oI oH)
  have hD := inside_trans hL hK
  RatioInterval.Sequence.overlap_mono
    (overlap_of_sub (overlap_taylorError_toFun n hK c oL hL (inside_trans iI hI)
      (inside_trans iS hH) i m))
    (((G Nat.zero).map m).inside _ _ (RatioInterval.ordered_point _) iS (inside_trans hH hD))
    (RatioInterval.inside_add
      (taylorSum_inside G n m (RatioInterval.ordered_point _) (RatioInterval.ordered_point _) iI iH
        (inside_trans hI hD))
      (RatioInterval.mul_inside (RatioInterval.ordered_point _) (((G n).map i).ordered L oL hD)
        (RatioInterval.inside_congr (intervalPow_point H.lower n) (same_refl _)
          (intervalPow_inside (RatioInterval.ordered_point _) iH n)) (inside_refl _)))

/-! ### The converse -/

private theorem overlap_of_scaled {c : FiniteRatio} (hc : Lt zero c) {I J : RatioInterval}
    (oI : Ordered I) (oJ : Ordered J) (h : Overlap ((point c).mul I) ((point c).mul J)) :
    Overlap I J :=
  have h' := RatioInterval.overlap_congr
    (RatioInterval.point_mul_of_nonneg (FiniteRatio.le_of_lt hc) oI)
    (RatioInterval.point_mul_of_nonneg (FiniteRatio.le_of_lt hc) oJ) h
  And.intro (FiniteRatio.le_of_mul_le_mul_left hc h'.left)
    (FiniteRatio.le_of_mul_le_mul_left hc h'.right)

private theorem pow_pos {q : FiniteRatio} (h : Lt zero q) (n : Nat) : Lt zero (ratios.pow q n) :=
  Nat.rec (motive := fun n => Lt zero (ratios.pow q n)) FiniteRatio.zero_lt_one
    (fun _ ih => FiniteRatio.mul_pos h ih) n

/-- The Taylor formula is sharp. On an interval `K` of positive length the errors of the Taylor
polynomials with terms below order `n` lie in `h ^ n J` for all rational `x` and `x + h` in `K`
exactly when `J` contains the values of the divided derivative of order `n` at all rational points
of `K`. -/
theorem overlap_taylorError_iff {G : Nat → StreamExtension D} (n : Nat) (hK : Inside K D)
    (positive : Lt K.lower K.upper) (c : DividedDerivatives G n K) {J : RatioInterval}
    (oJ : Ordered J) :
    Iff (∀ x h, Inside (point x) K → Inside (point (x.add h)) K → ∀ m,
        Overlap (taylorError G n x h m) ((point (ratios.pow h n)).mul J))
      (∀ y, Inside (point y) K → ∀ i, Overlap ((G n).value y i) J) :=
  Iff.intro
    (fun e y hy i =>
      have close (k : Nat) : And (Le ((G n).value y i).lower (J.upper.add (dyadic k)))
          (Le J.lower (((G n).value y i).upper.add (dyadic k))) :=
        let ε := dyadic k
        have hε : Lt zero ε := FiniteRatio.dyadic_pos k
        (exists_short_interval positive hy ((G n).precision_pos ε hε)).elim (fun u hu =>
          hu.elim (fun v w =>
            let I : RatioInterval := ⟨u, v⟩
            let h := v.sub u
            let m := Nat.max i ((G n).stage ε)
            let R := ((G n).map m).toFun I
            have l : Le u v := w.left.left.left
            have iK : Inside I K := w.right.left
            have iD : Inside I D := inside_trans iK hK
            have back : Equivalent (u.add h) v :=
              prove rationalRing rationalRingLaws (.cons u (.cons v (Variables.nil rationalRing)))
                (.add e0 (.sub e1 e0)) e1 rfl
            have iu : Inside (point u) I := left_inside l
            have iv : Inside (point (u.add h)) I :=
              RatioInterval.inside_congr (RatioInterval.Sequence.point_congr (equivalent_symm back))
                (same_refl I) (right_inside l)
            have oR : Ordered R := ((G n).map m).ordered I l iD
            have both : Overlap ((point (ratios.pow h n)).mul R)
                ((point (ratios.pow h n)).mul J) :=
              RatioInterval.Sequence.overlap_trans_of_convergent
                (I := fun _ => (point (ratios.pow h n)).mul R)
                (J := taylorError G n u h) (K := fun _ => (point (ratios.pow h n)).mul J)
                (fun _ _ _ => inside_refl _)
                (convergent_taylorError G n (inside_trans iu iD) (inside_trans iv iD))
                (fun _ _ _ => inside_refl _)
                (RatioInterval.Sequence.overlap_symm
                  (overlap_taylorError_toFun (L := I) n hK c l iK iu iv m))
                (e u h (inside_trans iu iK) (inside_trans iv iK)) Nat.zero
            have meet : Overlap R J :=
              overlap_of_scaled (pow_pos (FiniteRatio.sub_pos_iff.mpr w.left.left) n) oR oJ both
            have wR : Le R.upper (R.lower.add ε) := FiniteRatio.sub_le_iff_le_add.mp
              ((G n).narrow ε I m hε l iD w.left.right (Nat.le_max_right i _))
            have at_y : Inside ((G n).value y m) R :=
              ((G n).map m).inside _ I (RatioInterval.ordered_point y) w.right.right iD
            have deep : Inside ((G n).value y m) ((G n).value y i) :=
              (G n).nested_value (inside_trans hy hK) i m (Nat.le_max_left i _)
            have oy : Ordered ((G n).value y m) := (G n).ordered_value (inside_trans hy hK) m
            And.intro
              (FiniteRatio.le_trans deep.left (FiniteRatio.le_trans oy
                (FiniteRatio.le_trans at_y.right (FiniteRatio.le_trans wR
                  (FiniteRatio.add_le_add meet.left (FiniteRatio.le_refl ε))))))
              (FiniteRatio.le_trans meet.right (FiniteRatio.le_trans wR
                (FiniteRatio.add_le_add (FiniteRatio.le_trans at_y.left (FiniteRatio.le_trans oy
                  deep.right)) (FiniteRatio.le_refl ε))))))
      have scaled {a b : FiniteRatio} (h : ∀ k, Le a (b.add (dyadic k))) : Le a b :=
        FiniteRatio.le_of_forall_dyadic (K := one) (fun k => FiniteRatio.le_congr
          (equivalent_refl _) (FiniteRatio.add_congr (equivalent_refl _)
            (equivalent_symm (ratiosLaws.one_mul _))) (h k))
      And.intro (scaled (fun k => (close k).left)) (scaled (fun k => (close k).right)))
    (fun g _ _ hx hh m => overlap_taylorError n hK c hx hh
      (fun y hy => g y ((RatioInterval.mem_iff_of_ordered (FiniteRatio.le_of_lt positive)).mp
        (RatioInterval.mem_of_between
          ((RatioInterval.mem_iff_of_ordered (FiniteRatio.le_of_lt positive)).mpr hx)
          ((RatioInterval.mem_iff_of_ordered (FiniteRatio.le_of_lt positive)).mpr hh) hy))) m)

end StreamExtension

end Omega.Integral
