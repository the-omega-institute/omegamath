/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Sawtooth

/-!
Omega original.

The explicit scheme in divergence form for the flow `u_t = (A(u_x))_x` with an increasing function
`A` of slope at most `a`. Under the condition `2 a k ≤ h²` on the time step `k` and the place step
`h` the scheme keeps the order of solutions. The maximum of the difference of two solutions does not
grow, and the error is at most the initial error plus the sum of the residuals. The condition is
necessary.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

/-- The function `A` is increasing with a slope of at most `a`: for `x ≤ y` the difference
`A(y) - A(x)` lies between `0` and `a (y - x)`. -/
def SlopeWithin (a : FiniteRatio) (A : FiniteRatio → FiniteRatio) : Prop :=
  ∀ x y, Le x y → And (Le zero ((A y).sub (A x))) (Le ((A y).sub (A x)) (a.mul (y.sub x)))

/-- The difference in place of the level `n` between `j` and `j + 1`, divided by the step `h`. -/
def gridSlope (h : FiniteRatio) (u : Nat → Int → FiniteRatio) (n : Nat) (j : Int) : FiniteRatio :=
  (((u n (j.add Int.one)).sub (u n j)).mul h.inv)

/-- The equation of the scheme: the new value at `j` is the old value plus `k / h` times the
difference of the fluxes `A(slope)` at the two sides of `j`, plus the source `s(n, j)`. The function
`A n j` belongs to the edge between `j` and `j + 1` at the time `n`. -/
def FlowStep (h k : FiniteRatio) (A : Nat → Int → FiniteRatio → FiniteRatio)
    (u s : Nat → Int → FiniteRatio) (n : Nat) (j : Int) : Prop :=
  Equivalent (u n.succ j) (((u n j).add ((k.mul h.inv).mul ((A n j (gridSlope h u n j)).sub
      (A n (j.sub Int.one) (gridSlope h u n ((j.sub Int.one))))))).add (s n j))

variable {a h k : FiniteRatio} {A : Nat → Int → FiniteRatio → FiniteRatio}
  {u v s t : Nat → Int → FiniteRatio}

/-- The bound of the slopes of an increasing function is nonnegative. -/
theorem SlopeWithin.nonneg {A : FiniteRatio → FiniteRatio} (hA : SlopeWithin a A) : Le zero a :=
  have g := hA zero one FiniteRatio.zero_le_one
  le_trans (le_trans g.left g.right) (le_of_equivalent (prove rationalRing rationalRingLaws (.cons a
      (Variables.nil rationalRing)) (.mul e0 (.sub .one .zero)) e0 rfl))

/-- A function with a bounded slope respects equality of values. -/
theorem SlopeWithin.congr {A : FiniteRatio → FiniteRatio} (hA : SlopeWithin a A)
    {x y : FiniteRatio} (e : Equivalent x y) :
    Equivalent (A x) (A y) :=
  FiniteRatio.le_antisymm
    (FiniteRatio.sub_nonneg_iff.mp (hA _ _ (le_of_equivalent e)).left)
    (FiniteRatio.sub_nonneg_iff.mp (hA _ _ (ge_of_equivalent e)).left)

/-- If `x - y ≤ d` with `d ≥ 0`, then `A(x) - A(y) ≤ a d`. -/
theorem SlopeWithin.sub_le {A : FiniteRatio → FiniteRatio} (hA : SlopeWithin a A)
    {x y d : FiniteRatio} (hd : Le zero d) (h : Le (x.sub y) d) : Le ((A x).sub (A y)) (a.mul d) :=
  (FiniteRatio.le_total x y).elim
    (fun l => le_of_certificate (add_le_add (hA x y l).left (mul_nonneg hA.nonneg hd)) (prove
        rationalRing rationalRingLaws (.cons (A x) (.cons (A y) (.cons a (.cons d (Variables.nil
        rationalRing))))) (.add (.sub e0 e1) (.add (.sub e1 e0) (.mul e2 e3))) (.add (.mul e2 e3)
        (.add .zero .zero)) rfl))
    (fun l => le_trans (hA y x l).right (mul_le_mul_of_nonneg_left hA.nonneg h))

/-- **One step keeps an upper bound.** Let `2 a k ≤ h²`. If `u - v ≤ m` at the three places
`j - 1`, `j`, `j + 1` at the time `n`, and the sources satisfy `s ≤ t + σ` at `j`, then
`u - v ≤ m + σ` at the place `j` at the time `n + 1`. -/
theorem flow_step_le {n : Nat} {j : Int} {m σ : FiniteRatio} (hh : Lt zero h) (hk : Le zero k)
    (steps : Le (((one.add one).mul a).mul k) (h.mul h)) (hA : ∀ i, SlopeWithin a (A n i))
    (hu : FlowStep h k A u s n j) (hv : FlowStep h k A v t n j)
    (left : Le ((u n (j.sub Int.one)).sub (v n (j.sub Int.one))) m) (here : Le ((u n j).sub (v n j))
        m)
    (right : Le ((u n (j.add Int.one)).sub (v n (j.add Int.one))) m) (hs : Le ((s n j).sub (t n j))
        σ) :
    Le ((u n.succ j).sub (v n.succ j)) (m.add σ) :=
  let H := h.inv
  let i := (j.sub Int.one)
  let b := ((u n j).sub (v n j))
  let d := ((m.sub ((u n j).sub (v n j))).mul h.inv)
  let p := gridSlope h u n
  let q := gridSlope h v n
  have hH : Le zero H := FiniteRatio.inv_nonneg hh.left
  have room : Le zero (m.sub b) := FiniteRatio.sub_nonneg_iff.mpr here
  have hd : Le zero d := mul_nonneg room hH
  have hkH : Le zero (k.mul H) := mul_nonneg hk hH
  have back (w : Nat → Int → FiniteRatio) : Equivalent (w n (((j.sub Int.one).add Int.one))) (w n j)
      :=
    same_place rationalRingLaws (w n) (prove intRing intRingLaws (.cons j (Variables.nil intRing))
        (.add (.sub e0 .one) .one) e0 rfl)
  have rise : Le ((A n j (p j)).sub (A n j (q j))) (a.mul d) := (hA j).sub_le hd
    (le_of_certificate (mul_le_mul_of_nonneg_right hH right) (prove rationalRing rationalRingLaws
        (.cons (u n (j.add Int.one)) (.cons (u n j) (.cons H (.cons (v n (j.add Int.one)) (.cons
        (v n j) (.cons m (Variables.nil rationalRing))))))) (.add (.sub (.mul (.sub e0 e1) e2)
        (.mul (.sub e3 e4) e2)) (.mul e5 e2)) (.add (.mul (.sub e5 (.sub e1 e4)) e2) (.mul (.sub e0
        e3) e2)) rfl))
  have fall : Le ((A n i (q i)).sub (A n i (p i))) (a.mul d) := (hA i).sub_le hd
    (le_of_certificate (add_le_add (mul_le_mul_of_nonneg_right hH left) (add_le_add
        (le_of_equivalent (mul_congr (back v) (equivalent_refl H))) (ge_of_equivalent (mul_congr
        (back u) (equivalent_refl H))))) (prove rationalRing rationalRingLaws (.cons
        (v n ((j.sub Int.one).add Int.one)) (.cons (v n (j.sub Int.one)) (.cons H (.cons
        (u n ((j.sub Int.one).add Int.one)) (.cons (u n (j.sub Int.one)) (.cons m (.cons (v n j)
        (.cons (u n j) (Variables.nil rationalRing))))))))) (.add (.sub (.mul (.sub e0 e1) e2)
        (.mul (.sub e3 e4) e2)) (.add (.mul e5 e2) (.add (.mul e6 e2) (.mul e3 e2))))
        (.add (.mul (.sub e5 (.sub e7 e6)) e2) (.add (.mul (.sub e4 e1) e2) (.add (.mul e0 e2)
        (.mul e7 e2)))) rfl))
  have unit : Equivalent (h.mul H) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hh)
  have total : Le ((((one.add one).mul a).mul k).mul ((H.mul H).mul (m.sub b))) (m.sub b) :=
    le_trans (mul_le_mul_of_nonneg_right (mul_nonneg (mul_nonneg hH hH) room) steps)
      (le_of_equivalent (eqv_of_certificate (mul_congr (mul_congr unit unit) (equivalent_refl (m.sub
          b))) (prove rationalRing rationalRingLaws (.cons h (.cons H (.cons m (.cons b
          (Variables.nil rationalRing))))) (.add (.mul (.mul e0 e0) (.mul (.mul e1 e1) (.sub e2
          e3))) (.mul (.mul .one .one) (.sub e2 e3))) (.add (.sub e2 e3) (.mul (.mul (.mul e0 e1)
          (.mul e0 e1)) (.sub e2 e3))) rfl)))
  (le_of_certificate (add_le_add (le_of_equivalent hu) (add_le_add (ge_of_equivalent hv) (add_le_add
      (mul_le_mul_of_nonneg_left hkH rise) (add_le_add (mul_le_mul_of_nonneg_left hkH fall)
      (add_le_add total hs))))) (prove rationalRing rationalRingLaws (.cons (u n.succ j) (.cons
      (v n.succ j) (.cons (u n j) (.cons k (.cons H (.cons (A n j (p j)) (.cons (A n i (p i)) (.cons
      (s n j) (.cons a (.cons m (.cons (v n j) (.cons σ (.cons (A n j (q j)) (.cons (A n i (q i))
      (.cons (t n j) (Variables.nil rationalRing)))))))))))))))) (.add (.sub e0 e1)
      (.add (.add (.add e2 (.mul (.mul e3 e4) (.sub e5 e6))) e7) (.add e1 (.add (.mul (.mul e3 e4)
      (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.mul (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero)))))))))) (.sub e2 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ .zero))))))))))))) e4))) (.add (.mul (.mul e3 e4)
      (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.mul (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero)))))))))) (.sub e2 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ .zero))))))))))))) e4)))
      (.add (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero)))))))))) (.sub e2 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ .zero)))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero)))))))))))))))))) (.add
      (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero))))))))))))) (.add e0
      (.add (.add (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero))))))))))) (.mul (.mul e3 e4)
      (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ .zero)))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ .zero)))))))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ .zero)))))))))))))))) (.add (.mul (.mul e3 e4) (.sub e5
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero))))))))))))))) (.add (.mul (.mul e3 e4)
      (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ .zero)))))))))))))) e6)) (.add (.mul (.mul (.mul (.add .one .one)
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) e3)
      (.mul (.mul e4 e4) (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero)))))))))) (.sub e2 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ .zero))))))))))))))) (.sub e7
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ .zero)))))))))))))))))))))) rfl))

/-- **Comparison.** Let `2 a k ≤ h²`. If `u - v ≤ m` at time zero and the sources satisfy
`s(l, j) - t(l, j) ≤ σ(l)` at the times `l < n`, then `u - v` is at most
`m + σ(0) + ... + σ(n - 1)` at the time `n`. With `m = 0` and `σ = 0` the scheme keeps the order of
two solutions. -/
theorem flow_sub_le {m : FiniteRatio} {σ : Nat → FiniteRatio} {n : Nat} (hh : Lt zero h)
    (hk : Le zero k) (steps : Le (((one.add one).mul a).mul k) (h.mul h))
    (hA : ∀ l, Nat.lt l n → ∀ i, SlopeWithin a (A l i))
    (hu : ∀ l, Nat.lt l n → ∀ i, FlowStep h k A u s l i)
    (hv : ∀ l, Nat.lt l n → ∀ i, FlowStep h k A v t l i)
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)) m)
    (hs : ∀ l, Nat.lt l n → ∀ i, Le ((s l i).sub (t l i)) (σ l)) (j : Int) :
    Le ((u n j).sub (v n j)) (m.add (sum σ n)) :=
  have all : ∀ l, Nat.le l n → ∀ j, Le ((u l j).sub (v l j)) (m.add (sum σ l)) := fun l =>
    Nat.rec (motive := fun l => Nat.le l n → ∀ j, Le ((u l j).sub (v l j)) (m.add (sum σ l)))
      (fun _ j => le_trans (start j) (le_of_equivalent (prove rationalRing rationalRingLaws (.cons m
          (Variables.nil rationalRing)) e0 (.add e0 .zero) rfl)))
      (fun l ih hl j =>
        have before := ih (Nat.le_of_succ_le hl)
        le_trans (flow_step_le hh hk steps (hA l hl) (hu l hl j) (hv l hl j)
          (before (j.sub Int.one)) (before j) (before (j.add Int.one)) (hs l hl j))
          (le_of_equivalent (prove rationalRing rationalRingLaws (.cons m (.cons (sum σ l) (.cons
              (σ l) (Variables.nil rationalRing)))) (.add (.add e0 e1) e2) (.add e0 (.add e1 e2))
              rfl))) l
  all n (Nat.le_refl n) j

/-- **The maximum of the difference of two solutions.** Let `2 a k ≤ h²`. If `|u - v| ≤ m` at time
zero and the sources differ by at most `σ(l)` at the times `l < n`, then `|u - v|` is at most
`m + σ(0) + ... + σ(n - 1)` at the time `n`. -/
theorem flow_abs_le {m : FiniteRatio} {σ : Nat → FiniteRatio} {n : Nat} (hh : Lt zero h)
    (hk : Le zero k) (steps : Le (((one.add one).mul a).mul k) (h.mul h))
    (hA : ∀ l, Nat.lt l n → ∀ i, SlopeWithin a (A l i))
    (hu : ∀ l, Nat.lt l n → ∀ i, FlowStep h k A u s l i)
    (hv : ∀ l, Nat.lt l n → ∀ i, FlowStep h k A v t l i)
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs m)
    (hs : ∀ l, Nat.lt l n → ∀ i, Le ((s l i).sub (t l i)).abs (σ l)) (j : Int) :
    Le ((u n j).sub (v n j)).abs (m.add (sum σ n)) :=
  have flip (x y : FiniteRatio) : Equivalent (x.sub y).neg (y.sub x) := prove rationalRing
      rationalRingLaws (.cons x (.cons y (Variables.nil rationalRing))) (.neg (.sub e0 e1)) (.sub e1
      e0) rfl
  have other {x y m : FiniteRatio} (h : Le (x.sub y).abs m) : Le (y.sub x) m :=
    le_trans (ge_of_equivalent (flip x y)) (neg_le_of_abs_le h)
  abs_le
    (flow_sub_le hh hk steps hA hu hv (fun i => le_of_abs_le (start i))
      (fun l hl i => le_of_abs_le (hs l hl i)) j)
    (le_trans (le_of_equivalent (flip (u n j) (v n j)))
      (flow_sub_le hh hk steps hA hv hu (fun i => other (start i))
        (fun l hl i => other (hs l hl i)) j))

/-- **The maximum does not grow.** Let `2 a k ≤ h²`. If two solutions without sources differ by at
most `m` at time zero, they differ by at most `m` at all times. -/
theorem flow_contraction {m : FiniteRatio} (hh : Lt zero h) (hk : Le zero k)
    (steps : Le (((one.add one).mul a).mul k) (h.mul h)) (hA : ∀ l i, SlopeWithin a (A l i))
    (hu : ∀ l i, FlowStep h k A u (fun _ _ => zero) l i)
    (hv : ∀ l i, FlowStep h k A v (fun _ _ => zero) l i)
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs m) (n : Nat) (j : Int) :
    Le ((u n j).sub (v n j)).abs m :=
  le_trans (flow_abs_le (σ := fun _ => zero) hh hk steps (fun l _ => hA l) (fun l _ => hu l)
      (fun l _ => hv l) start (fun _ _ _ => le_of_equivalent
        (equivalent_trans (FiniteRatio.abs_congr (prove rationalRing rationalRingLaws (Variables.nil
            rationalRing) (.sub .zero .zero) .zero rfl))
          (FiniteRatio.abs_of_nonneg (le_refl zero)))) j)
    (le_of_equivalent (equivalent_trans (add_congr (equivalent_refl m)
      (equivalent_trans (sum_const zero n) (FiniteRatio.mul_zero _)))
      (rationalRingLaws.add_zero m)))

end Omega.GridScheme
