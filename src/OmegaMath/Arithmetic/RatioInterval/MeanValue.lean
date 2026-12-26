/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Bisection

/-!
Omega original.

The mean value inequality on exact ratios for a function with a derivative up to a quadratic
error, proved by halving, without an intermediate point. A derivative that is positive at every
ratio of an interval makes the function strictly increasing there.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5)
open FiniteRatio (Le Lt Equivalent zero one dyadic twoPow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)

/-- At all points `x`, `y` of `K` the increment `f y - f x` differs from `d x * (y - x)` by at most
`C * (y - x)^2`. -/
def HasDerivative (f d : FiniteRatio → FiniteRatio) (C : FiniteRatio) (K : RatioInterval) : Prop :=
  ∀ x y, Mem x K → Mem y K →
    Le (((f y).sub (f x)).sub ((d x).mul (y.sub x))).abs (C.mul ((y.sub x).mul (y.sub x)))

/-- A ratio between two points of an interval is a point of it. -/
theorem mem_of_between {x y z : FiniteRatio} {K : RatioInterval} (hx : Mem x K) (hy : Mem y K)
    (l : Le x z) (g : Le z y) : Mem z K :=
  And.intro (FiniteRatio.le_trans hx.left l) (FiniteRatio.le_trans g hy.right)

/-- A ratio that is at most `T / 2^k` for every `k` is at most zero. -/
theorem le_zero_of_le_mul_dyadic {e T : FiniteRatio} (h : ∀ k, Le e (T.mul (dyadic k))) :
    Le e zero :=
  (FiniteRatio.lt_or_le zero e).elim
    (fun pos =>
      let s := T.num.natAbs
      let k := e.denPred.succ
      have le := FiniteRatio.le_trans (h (k.add s))
        (FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.dyadic_pos _).left
          (FiniteRatio.le_trans (FiniteRatio.le_abs_self T) (FiniteRatio.abs_le_twoPow T)))
      have small : Le e (dyadic k) :=
        FiniteRatio.le_congr (equivalent_refl e) (FiniteRatio.twoPow_mul_dyadic s k) le
      False.elim (Nat.not_le_of_lt (Nat.le_refl e.denPred.succ) (FiniteRatio.dyadic_le_iff.mp
        (FiniteRatio.le_trans (FiniteRatio.dyadic_le_of_pos pos) small))))
    (fun g => g)

/-- The derivative of the negative is the negative of the derivative, with the same constant. -/
theorem hasDerivative_neg {f d : FiniteRatio → FiniteRatio} {C : FiniteRatio} {K : RatioInterval}
    (h : HasDerivative f d C K) :
    HasDerivative (fun x => (f x).neg) (fun x => (d x).neg) C K :=
  fun x y hx hy =>
    have e : Equivalent ((((f y).neg.sub (f x).neg).sub ((d x).neg.mul (y.sub x))))
        (((f y).sub (f x)).sub ((d x).mul (y.sub x))).neg :=
      prove rationalRing rationalRingLaws
        (.cons (f x) (.cons (f y) (.cons (d x) (.cons x (.cons y (Variables.nil rationalRing))))))
        (.sub (.sub (.neg e1) (.neg e0)) (.mul (.neg e2) (.sub e4 e3)))
        (.neg (.sub (.sub e1 e0) (.mul e2 (.sub e4 e3)))) rfl
    FiniteRatio.le_congr (equivalent_symm (equivalent_trans (FiniteRatio.abs_congr e)
      (FiniteRatio.abs_neg _))) (equivalent_refl _) (h x y hx hy)

/-- One step of the derivative estimate, with the error on the side of the increment. -/
private theorem increment_ge {f d : FiniteRatio → FiniteRatio} {C m : FiniteRatio}
    {K : RatioInterval} (h : HasDerivative f d C K) (hm : ∀ z, Mem z K → Le m (d z))
    {x y : FiniteRatio} (hx : Mem x K) (hy : Mem y K) (l : Le x y) :
    Le (m.mul (y.sub x)) (((f y).sub (f x)).add (C.mul ((y.sub x).mul (y.sub x)))) :=
  let w := y.sub x
  let u := (f y).sub (f x)
  let E := C.mul (w.mul w)
  have a : Le (m.mul w) ((d x).mul w) :=
    FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.sub_nonneg_iff.mpr l) (hm x hx)
  have b : Le E.neg (u.sub ((d x).mul w)) := (FiniteRatio.abs_le_iff.mp (h x y hx hy)).left
  have c := FiniteRatio.add_le_add_right b (((d x).mul w).add E)
  FiniteRatio.le_trans a (FiniteRatio.le_congr
    (prove rationalRing rationalRingLaws
      (.cons E (.cons ((d x).mul w) (Variables.nil rationalRing)))
      (.add (.neg e0) (.add e1 e0)) e1 rfl)
    (prove rationalRing rationalRingLaws
      (.cons E (.cons ((d x).mul w) (.cons u (Variables.nil rationalRing))))
      (.add (.sub e2 e1) (.add e1 e0)) (.add e2 e0) rfl) c)

private abbrev h2 : FiniteRatio := ⟨Int.one, Nat.zero.succ⟩

private theorem halved_error (C d w : FiniteRatio) {a b : FiniteRatio}
    (ha : Equivalent a w.half) (hb : Equivalent b w.half) :
    Equivalent (((C.mul d).mul (a.mul a)).add ((C.mul d).mul (b.mul b)))
      ((C.mul (d.mul h2)).mul (w.mul w)) :=
  have e := FiniteRatio.mul_congr (equivalent_refl (C.mul d)) (FiniteRatio.mul_congr ha ha)
  have g := FiniteRatio.mul_congr (equivalent_refl (C.mul d)) (FiniteRatio.mul_congr hb hb)
  equivalent_trans (FiniteRatio.add_congr e g)
    (equivalent_trans
      (prove rationalRing rationalRingLaws
        (.cons C (.cons d (.cons w (.cons h2 (Variables.nil rationalRing)))))
        (.add (.mul (.mul e0 e1) (.mul (.mul e2 e3) (.mul e2 e3)))
          (.mul (.mul e0 e1) (.mul (.mul e2 e3) (.mul e2 e3))))
        (.mul (.mul e0 (.mul e1 e3)) (.mul e2 (.add (.mul e2 e3) (.mul e2 e3)))) rfl)
      (FiniteRatio.mul_congr (equivalent_refl _)
        (FiniteRatio.mul_congr (equivalent_refl w) (FiniteRatio.half_add_half w))))

private theorem increment_ge_dyadic {f d : FiniteRatio → FiniteRatio} {C m : FiniteRatio}
    {K : RatioInterval} (h : HasDerivative f d C K) (hm : ∀ z, Mem z K → Le m (d z)) (k : Nat) :
    ∀ x y, Mem x K → Mem y K → Le x y → Le (m.mul (y.sub x))
      (((f y).sub (f x)).add ((C.mul (dyadic k)).mul ((y.sub x).mul (y.sub x)))) :=
  Nat.rec (motive := fun k => ∀ x y, Mem x K → Mem y K → Le x y → Le (m.mul (y.sub x))
      (((f y).sub (f x)).add ((C.mul (dyadic k)).mul ((y.sub x).mul (y.sub x)))))
    (fun _ _ hx hy l => FiniteRatio.le_congr (equivalent_refl _)
      (FiniteRatio.add_congr (equivalent_refl _) (FiniteRatio.mul_congr
        (equivalent_symm (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl C)
          FiniteRatio.dyadic_zero) (rationalRingLaws.mul_one C))) (equivalent_refl _)))
      (increment_ge h hm hx hy l))
    (fun k ih x y hx hy l =>
      let I : RatioInterval := ⟨x, y⟩
      let z := I.midpoint
      have b := midpoint_between (I := I) l
      have hz := mem_of_between hx hy b.left b.right
      let E := (C.mul (dyadic k)).mul ((z.sub x).mul (z.sub x))
      let F := (C.mul (dyadic k)).mul ((y.sub z).mul (y.sub z))
      have s := FiniteRatio.add_le_add (ih x z hx hz b.left) (ih z y hz hy b.right)
      have error : Equivalent (E.add F)
          ((C.mul (dyadic k.succ)).mul ((y.sub x).mul (y.sub x))) :=
        equivalent_trans (halved_error C (dyadic k) (y.sub x) (width_lowerHalf I)
          (width_upperHalf I))
          (FiniteRatio.mul_congr (FiniteRatio.mul_congr (equivalent_refl C)
            (FiniteRatio.dyadic_mul k Nat.one)) (equivalent_refl _))
      FiniteRatio.le_congr
        (prove rationalRing rationalRingLaws
          (.cons m (.cons x (.cons y (.cons z (Variables.nil rationalRing)))))
          (.add (.mul e0 (.sub e3 e1)) (.mul e0 (.sub e2 e3))) (.mul e0 (.sub e2 e1)) rfl)
        (equivalent_trans
          (prove rationalRing rationalRingLaws
            (.cons (f x) (.cons (f y) (.cons (f z) (.cons E (.cons F
              (Variables.nil rationalRing))))))
            (.add (.add (.sub e2 e0) e3) (.add (.sub e1 e2) e4))
            (.add (.sub e1 e0) (.add e3 e4)) rfl)
          (FiniteRatio.add_congr (equivalent_refl _) error)) s) k

/-- If the derivative is at least `m` at every ratio in `K`, then the increment from `x` to `y ≥ x`
in `K` is at least `m * (y - x)`. -/
theorem mul_le_increment {f d : FiniteRatio → FiniteRatio} {C m : FiniteRatio}
    {K : RatioInterval} (h : HasDerivative f d C K) (hm : ∀ z, Mem z K → Le m (d z))
    {x y : FiniteRatio} (hx : Mem x K) (hy : Mem y K) (l : Le x y) :
    Le (m.mul (y.sub x)) ((f y).sub (f x)) :=
  let w := y.sub x
  let u := (f y).sub (f x)
  FiniteRatio.sub_nonneg_iff.mp (FiniteRatio.le_congr (equivalent_symm FiniteRatio.neg_zero)
    (FiniteRatio.neg_sub (m.mul w) u) (FiniteRatio.neg_le_neg
      (le_zero_of_le_mul_dyadic (T := C.mul (w.mul w)) (fun k =>
        FiniteRatio.sub_le_iff_le_add.mpr (FiniteRatio.le_congr (equivalent_refl _)
          (FiniteRatio.add_congr (equivalent_refl u)
            (prove rationalRing rationalRingLaws
              (.cons C (.cons (dyadic k) (.cons w (Variables.nil rationalRing))))
              (.mul (.mul e0 e1) (.mul e2 e2)) (.mul (.mul e0 (.mul e2 e2)) e1) rfl))
          (increment_ge_dyadic h hm k x y hx hy l))))))

/-- If the derivative is at most `M` at every ratio in `K`, then the increment from `x` to `y ≥ x`
in `K` is at most `M * (y - x)`. -/
theorem increment_le_mul {f d : FiniteRatio → FiniteRatio} {C M : FiniteRatio}
    {K : RatioInterval} (h : HasDerivative f d C K) (hM : ∀ z, Mem z K → Le (d z) M)
    {x y : FiniteRatio} (hx : Mem x K) (hy : Mem y K) (l : Le x y) :
    Le ((f y).sub (f x)) (M.mul (y.sub x)) :=
  FiniteRatio.le_of_neg_le_neg (FiniteRatio.le_congr (FiniteRatio.neg_mul M (y.sub x))
    (prove rationalRing rationalRingLaws
      (.cons (f x) (.cons (f y) (Variables.nil rationalRing)))
      (.sub (.neg e1) (.neg e0)) (.neg (.sub e1 e0)) rfl)
    (mul_le_increment (hasDerivative_neg h) (fun z hz => FiniteRatio.neg_le_neg (hM z hz))
      hx hy l))

/-- A function whose derivative is positive at every ratio in `K` is strictly increasing on `K`.
No common positive lower bound for the derivative is needed. -/
theorem strictlyIncreasing_of_derivative_pos {f d : FiniteRatio → FiniteRatio} {C : FiniteRatio}
    {K : RatioInterval} (h : HasDerivative f d C K) (pos : ∀ z, Mem z K → Lt zero (d z)) :
    StrictlyIncreasing f K :=
  have up : ∀ x y, Mem x K → Mem y K → Le x y → Le (f x) (f y) := fun x y hx hy l =>
    FiniteRatio.sub_nonneg_iff.mp (FiniteRatio.le_congr (FiniteRatio.zero_mul (y.sub x))
      (equivalent_refl _) (mul_le_increment h (fun z hz => (pos z hz).left) hx hy l))
  fun x y hx hy => Iff.intro (up x y hx hy) (fun g =>
    (FiniteRatio.lt_or_le y x).elim (fun l =>
      let w := x.sub y
      have hw : Lt zero w := FiniteRatio.sub_pos_iff.mpr l
      False.elim (lt_iff_not_le.mp (pos y hy) (le_zero_of_le_mul_dyadic (T := C.mul w) (fun k =>
        let e := w.mul (dyadic k)
        let z := y.add e
        have he : Lt zero e := FiniteRatio.mul_pos hw (FiniteRatio.dyadic_pos k)
        have small : Le e w := FiniteRatio.le_congr (equivalent_refl _)
          (rationalRingLaws.mul_one w) (FiniteRatio.mul_le_mul_of_nonneg_left hw.left
            (FiniteRatio.le_congr (equivalent_refl _) FiniteRatio.dyadic_zero
              (FiniteRatio.dyadic_le_iff.mpr (Nat.zero_le k))))
        have low : Le y z := (FiniteRatio.lt_add_of_pos he y).left
        have high : Le z x := FiniteRatio.le_sub_iff_add_le.mp small
        have hz := mem_of_between hy hx low high
        have flat : Le ((f z).sub (f y)) zero := FiniteRatio.sub_le_iff_le_add.mpr
          (FiniteRatio.le_congr (equivalent_refl _)
            (equivalent_symm (rationalRingLaws.add_zero (f y)))
            (FiniteRatio.le_trans (up z x hz hx high) g))
        have step : Equivalent (z.sub y) e := FiniteRatio.add_sub_cancel_left y e
        have b := (FiniteRatio.abs_le_iff.mp (h y z hy hz)).left
        have c := FiniteRatio.add_le_add b flat
        let E := C.mul ((z.sub y).mul (z.sub y))
        let D := (d y).mul (z.sub y)
        have bound : Le D E := FiniteRatio.le_of_add_le_add_left
          (z := ((f z).sub (f y)).sub (D.add E)) (FiniteRatio.le_congr
            (prove rationalRing rationalRingLaws
              (.cons E (.cons D (.cons ((f z).sub (f y)) (Variables.nil rationalRing))))
              (.add (.neg e0) e2) (.add (.sub e2 (.add e1 e0)) e1) rfl)
            (prove rationalRing rationalRingLaws
              (.cons E (.cons D (.cons ((f z).sub (f y)) (Variables.nil rationalRing))))
              (.add (.sub e2 e1) .zero) (.add (.sub e2 (.add e1 e0)) e0) rfl) c)
        FiniteRatio.le_of_mul_le_mul_left he (FiniteRatio.le_congr
          (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl (d y)) step)
            (FiniteRatio.mul_comm (d y) e))
          (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl C)
              (FiniteRatio.mul_congr step step))
            (prove rationalRing rationalRingLaws
              (.cons C (.cons w (.cons (dyadic k) (Variables.nil rationalRing))))
              (.mul e0 (.mul (.mul e1 e2) (.mul e1 e2)))
              (.mul (.mul e1 e2) (.mul (.mul e0 e1) e2)) rfl)) bound)))))
      (fun l => l))

/-- A function whose derivative is negative at every ratio in `K` is strictly decreasing on
`K`. -/
theorem strictlyDecreasing_of_derivative_neg {f d : FiniteRatio → FiniteRatio} {C : FiniteRatio}
    {K : RatioInterval} (h : HasDerivative f d C K) (neg : ∀ z, Mem z K → Lt (d z) zero) :
    StrictlyDecreasing f K :=
  have inc := strictlyIncreasing_of_derivative_pos (hasDerivative_neg h)
    (fun z hz => FiniteRatio.neg_pos_of_neg (neg z hz))
  fun x y hx hy => Iff.intro (fun l => FiniteRatio.le_of_neg_le_neg ((inc x y hx hy).mp l))
    (fun l => (inc x y hx hy).mpr (FiniteRatio.neg_le_neg l))

end Omega.RatioInterval
