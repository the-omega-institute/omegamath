/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Data.FiniteRatio.NatDiv
public import OmegaMath.Calculus.GridScheme.Flow.Monotone

/-!
Omega original.

The error of the explicit scheme for `u_t = (A(u_x))_x`, when the flux `A` is replaced by a function
with a known error `ε`, which enters the bound as `2 ε / h`. The maximum of the slopes does not
grow. The condition `2 a k ≤ h²` is necessary for the class of all increasing fluxes with a slope of
at most `a`: without it the sawtooth grows by a fixed factor in each step for the flux `a p`. For a
single flux `A` the maximum principle demands `k (A(s) - A(-s)) ≤ s h²` for `s ≥ 0`.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat pow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

variable {a h k : FiniteRatio} {A B : Nat → Int → FiniteRatio → FiniteRatio}
  {u v : Nat → Int → FiniteRatio}

/-! ### The error -/

/-- The values `v` satisfy the equation of the scheme at `(n, j)` up to `k τ`. -/
def FlowResidual (h k τ : FiniteRatio) (A : Nat → Int → FiniteRatio → FiniteRatio)
    (v : Nat → Int → FiniteRatio) (n : Nat) (j : Int) : Prop :=
  Le ((v n.succ j).sub ((v n j).add ((k.mul h.inv).mul ((A n j (gridSlope h v n j)).sub
      (A n (j.sub Int.one) (gridSlope h v n ((j.sub Int.one)))))))).abs (k.mul τ)

/-- **Error of the scheme in divergence form.** Let `A` be increasing with a slope of at most `a`
and let `2 a k ≤ h²`. Let `u` be computed with fluxes `B` that differ from `A` at the slopes of `u`
by at most `ε`, and let `v` satisfy the scheme for `A` up to `k τ`. Then `|u - v|` at the time `n`
is at most the initial error plus `n k (τ + 2 ε / h)`. -/
theorem flow_error {m τ ε : FiniteRatio} {n : Nat} (hh : Lt zero h) (hk : Le zero k)
    (steps : Le (((one.add one).mul a).mul k) (h.mul h))
    (hA : ∀ l, Nat.lt l n → ∀ i, SlopeWithin a (A l i))
    (hB : ∀ l, Nat.lt l n → ∀ i, Le ((B l i (gridSlope h u l i)).sub (A l i (gridSlope h u l
        i))).abs ε)
    (hu : ∀ l, Nat.lt l n → ∀ i, FlowStep h k B u (fun _ _ => zero) l i)
    (hv : ∀ l, Nat.lt l n → ∀ i, FlowResidual h k τ A v l i)
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs m) (j : Int) :
    Le ((u n j).sub (v n j)).abs (m.add (((ofNat n).mul k).mul (τ.add (((one.add one).mul ε).mul
        h.inv)))) :=
  let c := (k.mul h.inv)
  let D := fun (w : Nat → Int → FiniteRatio) (l : Nat) (i : Int) => ((A l i (gridSlope h w l i)).sub
      (A l (i.sub Int.one) (gridSlope h w l ((i.sub Int.one)))))
  let gap := fun (l : Nat) (i : Int) => ((B l i (gridSlope h u l i)).sub (A l i (gridSlope h u l
      i)))
  let s := fun (l : Nat) (i : Int) => (c.mul ((gap l i).sub (gap l (i.sub Int.one))))
  let t := fun (l : Nat) (i : Int) => ((v l.succ i).sub ((v l i).add (c.mul (D v l i))))
  have hc : Le zero c := mul_nonneg hk (FiniteRatio.inv_nonneg hh.left)
  le_trans (flow_abs_le (s := s) (t := t) (σ := fun _ => (k.mul (τ.add (((one.add one).mul ε).mul
      h.inv)))) hh hk steps hA
      (fun l hl i =>
        let p := gridSlope h u l i
        let q := gridSlope h u l (i.sub Int.one)
        let i' := (i.sub Int.one)
        (eqv_of_certificate (hu l hl i) (prove rationalRing rationalRingLaws (.cons (u l.succ i)
            (.cons (u l i) (.cons c (.cons (B l i p) (.cons (B l i' q) (.cons (A l i p) (.cons
            (A l i' q) (Variables.nil rationalRing)))))))) (.add e0 (.add (.add e1 (.mul e2 (.sub e3
            e4))) .zero)) (.add (.add (.add e1 (.mul e2 (.sub e5 e6))) (.mul e2 (.sub (.sub e3 e5)
            (.sub e4 e6)))) e0) rfl)))
      (fun l _ i => prove rationalRing rationalRingLaws (.cons (v l.succ i) (.cons (v l i) (.cons c
          (.cons (D v l i) (Variables.nil rationalRing))))) e0 (.add (.add e1 (.mul e2 e3)) (.sub e0
          (.add e1 (.mul e2 e3)))) rfl)
      start
      (fun l hl i => le_trans (abs_sub_le
          (abs_mul_le hc (abs_sub_le (hB l hl i) (hB l hl (i.sub Int.one)))) (hv l hl i))
        (le_of_equivalent (prove rationalRing rationalRingLaws (.cons k (.cons h.inv (.cons ε (.cons
            τ (Variables.nil rationalRing))))) (.add (.mul (.mul e0 e1) (.add e2 e2)) (.mul e0 e3))
            (.mul e0 (.add e3 (.mul (.mul (.add .one .one) e2) e1))) rfl))) j)
    (le_of_equivalent (add_congr (equivalent_refl m) (equivalent_trans (sum_const _ n)
      (equivalent_symm (rationalRingLaws.mul_assoc _ _ _)))))

/-- **Error up to the time `T`.** Under the hypotheses of `flow_error` for all times `l k ≤ T` the
error at every grid point with `n k ≤ T` is at most the initial error plus `T (τ + 2 ε / h)`. -/
theorem flow_error_until {m τ ε T : FiniteRatio} (hh : Lt zero h) (hk : Le zero k)
    (steps : Le (((one.add one).mul a).mul k) (h.mul h)) (hτ : Le zero τ) (hε : Le zero ε)
    (hA : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i, SlopeWithin a (A l i))
    (hB : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i,
      Le ((B l i (gridSlope h u l i)).sub (A l i (gridSlope h u l i))).abs ε)
    (hu : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i, FlowStep h k B u (fun _ _ => zero) l i)
    (hv : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i, FlowResidual h k τ A v l i)
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs m) :
    ∀ n : Nat, Le ((ofNat n).mul k) T → ∀ j,
      Le ((u n j).sub (v n j)).abs (m.add (T.mul (τ.add (((one.add one).mul ε).mul h.inv)))) :=
  fun n hn j =>
    have inside {l : Nat} (hl : Nat.lt l n) : Le ((ofNat l.succ).mul k) T :=
      le_trans (mul_le_mul_of_nonneg_right hk (ofNat_le hl)) hn
    have rate : Le zero (τ.add (((one.add one).mul ε).mul h.inv)) := add_nonneg hτ
      (mul_nonneg (mul_nonneg (ofNat_nonneg Nat.one.succ) hε) (FiniteRatio.inv_nonneg hh.left))
    le_trans (flow_error hh hk steps (fun l hl => hA l (inside hl)) (fun l hl => hB l (inside hl))
        (fun l hl => hu l (inside hl)) (fun l hl => hv l (inside hl)) start j)
      (add_le_add (le_refl m) (mul_le_mul_of_nonneg_right rate hn))

/-- **The error bound is attained.** For all nonnegative `m`, `k`, `τ`, `ε` and `h > 0` the flux
`A = 0`, the computed fluxes `ε (-1)^j` and the values `u = (m + 2 ε n k / h) (-1)^j` and
`v = -τ n k (-1)^j` satisfy the hypotheses of `flow_error`, and `|u - v|` is equal to the bound at
every grid point. -/
theorem flow_error_attained {m τ ε : FiniteRatio} (hh : Lt zero h) (hk : Le zero k)
    (hm : Le zero m) (hτ : Le zero τ) (hε : Le zero ε) :
    let B := fun (_ : Nat) (j : Int) (_ : FiniteRatio) => (ε.mul (sawtooth j))
    let u := fun (n : Nat) (j : Int) => ((m.add (((ofNat n).mul k).mul (((one.add one).mul ε).mul
        h.inv))).mul (sawtooth j))
    let v := fun (n : Nat) (j : Int) => ((((ofNat n).mul k).mul τ).neg.mul (sawtooth j))
    And (∀ l i, Le ((B l i (gridSlope h u l i)).sub zero).abs ε)
      (And (∀ l i, FlowStep h k B u (fun _ _ => zero) l i)
      (And (∀ l i, FlowResidual h k τ (fun _ _ _ => zero) v l i)
      (And (∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs m)
        (∀ n j, Equivalent ((u n j).sub (v n j)).abs (m.add (((ofNat n).mul k).mul (τ.add
            (((one.add one).mul ε).mul h.inv)))))))) :=
  let H := h.inv
  have size {c : FiniteRatio} (hc : Le zero c) (j : Int) : Equivalent (c.mul (sawtooth j)).abs c :=
    equivalent_trans (FiniteRatio.abs_mul_of_nonneg_left hc _)
      (equivalent_trans (mul_congr (equivalent_refl c) (abs_sawtooth j))
        (rationalRingLaws.mul_one c))
  have rate : Le zero (τ.add (((one.add one).mul ε).mul H)) := add_nonneg hτ
    (mul_nonneg (mul_nonneg (ofNat_nonneg Nat.one.succ) hε) (FiniteRatio.inv_nonneg hh.left))
  have all (n : Nat) (j : Int) : Equivalent
      (((m.add (((ofNat n).mul k).mul (((one.add one).mul ε).mul H))).mul (sawtooth j)).sub
          ((((ofNat n).mul k).mul τ).neg.mul (sawtooth j))).abs
      (m.add (((ofNat n).mul k).mul (τ.add (((one.add one).mul ε).mul H)))) :=
    let N := ofNat n
    equivalent_trans (FiniteRatio.abs_congr
      (prove rationalRing rationalRingLaws (.cons m (.cons N (.cons k (.cons ε (.cons H (.cons
          (sawtooth j) (.cons τ (Variables.nil rationalRing)))))))) (.sub (.mul (.add e0
          (.mul (.mul e1 e2) (.mul (.mul (.add .one .one) e3) e4))) e5)
          (.mul (.neg (.mul (.mul e1 e2) e6)) e5)) (.mul (.add e0 (.mul (.mul e1 e2) (.add e6
          (.mul (.mul (.add .one .one) e3) e4)))) e5) rfl))
      (size (add_nonneg hm (mul_nonneg (mul_nonneg (ofNat_nonneg n) hk) rate)) j)
  And.intro
    (fun _ i => abs_le_congr (prove rationalRing rationalRingLaws (.cons ε (.cons (sawtooth i)
        (Variables.nil rationalRing))) (.mul e0 e1) (.sub (.mul e0 e1) .zero) rfl)
      (le_of_equivalent (size hε i)))
  (And.intro
    (fun l i =>
      let N := ofNat l
      let c := ((k.mul H).mul ε)
      (eqv_of_certificate (add_congr (mul_congr (ofNat_succ l) (equivalent_refl
          ((k.mul (((one.add one).mul ε).mul H)).mul (sawtooth i)))) (mul_congr (equivalent_refl c)
          (sawtooth_left i))) (prove rationalRing rationalRingLaws (.cons m (.cons (ofNat l.succ)
          (.cons k (.cons ε (.cons H (.cons (sawtooth i) (.cons N (.cons (sawtooth (i.sub Int.one))
          (Variables.nil rationalRing))))))))) (.add (.mul (.add e0 (.mul (.mul e1 e2)
          (.mul (.mul (.add .one .one) e3) e4))) e5) (.add (.mul (.add e6 .one) (.mul (.mul e2
          (.mul (.mul (.add .one .one) e3) e4)) e5)) (.mul (.mul (.mul e2 e4) e3) (.neg e5))))
          (.add (.add (.add (.mul (.add e0 (.mul (.mul e6 e2) (.mul (.mul (.add .one .one) e3) e4)))
          e5) (.mul (.mul e2 e4) (.sub (.mul e3 e5) (.mul e3 e7)))) .zero) (.add (.mul e1
          (.mul (.mul e2 (.mul (.mul (.add .one .one) e3) e4)) e5)) (.mul (.mul (.mul e2 e4) e3)
          e7))) rfl)))
  (And.intro
    (fun l i =>
      let N := ofNat l
      have e : Equivalent ((k.mul τ).mul (sawtooth i)).neg
          (((((ofNat l.succ).mul k).mul τ).neg.mul (sawtooth i)).sub ((((N.mul k).mul τ).neg.mul
              (sawtooth i)).add ((k.mul H).mul (zero.sub zero)))) :=
        eqv_of_certificate (mul_congr (ofNat_succ l) (equivalent_refl ((k.mul τ).mul (sawtooth i))))
            (prove rationalRing rationalRingLaws (.cons k (.cons τ (.cons (sawtooth i) (.cons N
            (.cons (ofNat l.succ) (.cons H (Variables.nil rationalRing)))))))
            (.add (.neg (.mul (.mul e0 e1) e2)) (.mul (.add e3 .one) (.mul (.mul e0 e1) e2)))
            (.add (.sub (.mul (.neg (.mul (.mul e4 e0) e1)) e2) (.add (.mul (.neg (.mul (.mul e3 e0)
            e1)) e2) (.mul (.mul e0 e5) (.sub .zero .zero)))) (.mul e4 (.mul (.mul e0 e1) e2))) rfl)
      abs_le_congr e (abs_neg_le (le_of_equivalent (size (mul_nonneg hk hτ) i))))
  (And.intro
    (fun i => le_trans (le_of_equivalent (all Nat.zero i))
      (le_of_equivalent (prove rationalRing rationalRingLaws (.cons m (.cons k (.cons τ (.cons ε
          (.cons H (Variables.nil rationalRing)))))) (.add e0 (.mul (.mul .zero e1) (.add e2
          (.mul (.mul (.add .one .one) e3) e4)))) e0 rfl)))
    all)))

/-- **Initial error and residual are attained for every flux.** Let the flux `A` be any function
that does not depend on the place, and let `m`, `k`, `τ` be nonnegative. The constants `u = m`
solve the scheme, the levels `v = -τ n k` satisfy it up to `k τ`, and `|u - v|` is equal to
`m + n k τ` at every grid point. -/
theorem flow_residual_attained {m τ : FiniteRatio} (A : Nat → FiniteRatio → FiniteRatio)
    (hk : Le zero k) (hm : Le zero m) (hτ : Le zero τ) :
    let u : Nat → Int → FiniteRatio := fun _ _ => m
    let v : Nat → Int → FiniteRatio := fun n _ => (((ofNat n).mul k).mul τ).neg
    And (∀ l i, FlowStep h k (fun l _ => A l) u (fun _ _ => zero) l i)
      (And (∀ l i, FlowResidual h k τ (fun l _ => A l) v l i)
        (∀ n j, Equivalent ((u n j).sub (v n j)).abs (m.add (((ofNat n).mul k).mul τ)))) :=
  let v : Nat → Int → FiniteRatio := fun n _ => (((ofNat n).mul k).mul τ).neg
  And.intro
    (fun l i =>
      let a := A l (gridSlope h (fun _ _ => m) l i)
      (prove rationalRing rationalRingLaws (.cons m (.cons k (.cons h.inv (.cons a (Variables.nil
          rationalRing))))) e0 (.add (.add e0 (.mul (.mul e1 e2) (.sub e3 e3))) .zero) rfl))
    (And.intro
      (fun l i =>
        let a := A l (gridSlope h v l i)
        have e : Equivalent (k.mul τ).neg
            ((((ofNat l.succ).mul k).mul τ).neg.sub ((((ofNat l).mul k).mul τ).neg.add
                ((k.mul h.inv).mul (a.sub a)))) :=
          eqv_of_certificate (mul_congr (ofNat_succ l) (equivalent_refl (k.mul τ))) (prove
              rationalRing rationalRingLaws (.cons k (.cons τ (.cons (ofNat l) (.cons (ofNat l.succ)
              (.cons h.inv (.cons a (Variables.nil rationalRing))))))) (.add (.neg (.mul e0 e1))
              (.mul (.add e2 .one) (.mul e0 e1))) (.add (.sub (.neg (.mul (.mul e3 e0) e1))
              (.add (.neg (.mul (.mul e2 e0) e1)) (.mul (.mul e0 e4) (.sub e5 e5)))) (.mul e3
              (.mul e0 e1))) rfl)
        abs_le_congr e (abs_neg_le
          (le_of_equivalent (FiniteRatio.abs_of_nonneg (mul_nonneg hk hτ)))))
      (fun n _ => equivalent_trans
        (FiniteRatio.abs_congr (prove rationalRing rationalRingLaws (.cons m (.cons (ofNat n) (.cons
            k (.cons τ (Variables.nil rationalRing))))) (.sub e0 (.neg (.mul (.mul e1 e2) e3)))
            (.add e0 (.mul (.mul e1 e2) e3)) rfl))
        (FiniteRatio.abs_of_nonneg
          (add_nonneg hm (mul_nonneg (mul_nonneg (ofNat_nonneg n) hk) hτ)))))

/-! ### Slopes -/

/-- **The slopes stay bounded.** If the flux does not depend on the place and `2 a k ≤ h²`, a bound
of the differences `|u(0, j + 1) - u(0, j)|` holds at all times. -/
theorem flow_difference_le {m : FiniteRatio} {A : Nat → FiniteRatio → FiniteRatio} (hh : Lt zero h)
    (hk : Le zero k) (steps : Le (((one.add one).mul a).mul k) (h.mul h)) (hA : ∀ l, SlopeWithin a
        (A l))
    (hu : ∀ l i, FlowStep h k (fun l _ => A l) u (fun _ _ => zero) l i)
    (start : ∀ i, Le ((u Nat.zero (i.add Int.one)).sub (u Nat.zero i)).abs m) (n : Nat) (j : Int) :
    Le ((u n (j.add Int.one)).sub (u n j)).abs m :=
  flow_contraction (A := fun l _ => A l) (u := fun n j => u n (j.add Int.one)) (v := u) hh hk steps
    (fun l _ => hA l)
    (fun l i =>
      have e : Eq ((i.add Int.one).sub Int.one) ((i.sub Int.one).add Int.one) := prove intRing
          intRingLaws (.cons i (Variables.nil intRing)) (.sub (.add e0 .one) .one) (.add (.sub e0
          .one) .one) rfl
      Eq.subst (motive := fun i' => Equivalent (u l.succ (i.add Int.one))
        (((u l (i.add Int.one)).add ((k.mul h.inv).mul ((A l (gridSlope h u l
            ((i.add Int.one)))).sub (A l (gridSlope h u l i'))))).add zero)) e
            (hu l (i.add Int.one)))
    hu start n j

/-! ### The condition on the steps is necessary -/

/-- The linear flux `a p` is increasing with the slope `a ≥ 0`. -/
theorem slopeWithin_linear (ha : Le zero a) : SlopeWithin a (fun p => a.mul p) := fun x y l =>
  And.intro (le_trans (mul_nonneg ha (FiniteRatio.sub_nonneg_iff.mpr l))
      (le_of_equivalent (prove rationalRing rationalRingLaws (.cons a (.cons y (.cons x
          (Variables.nil rationalRing)))) (.mul e0 (.sub e1 e2)) (.sub (.mul e0 e1) (.mul e0 e2))
          rfl)))
    (le_of_equivalent (prove rationalRing rationalRingLaws (.cons a (.cons y (.cons x (Variables.nil
        rationalRing)))) (.sub (.mul e0 e1) (.mul e0 e2)) (.mul e0 (.sub e1 e2)) rfl))

/-- The factor `1 - 4 a k / h²` of the sawtooth in one step. -/
def sawtoothFactor (a h k : FiniteRatio) : FiniteRatio := (one.sub ((((one.add one).add one).add
    one).mul ((a.mul k).mul (h.inv.mul h.inv))))

/-- The values `(1 - 4 a k / h²)^n (-1)^j`. -/
def sawtoothFlow (a h k : FiniteRatio) (n : Nat) (j : Int) : FiniteRatio :=
  (pow (sawtoothFactor a h k) n).mul (sawtooth j)

/-- These values solve the scheme with the linear flux `a p`. -/
theorem sawtoothFlow_step (a h k : FiniteRatio) (n : Nat) (j : Int) :
    FlowStep h k (fun _ _ p => a.mul p) (sawtoothFlow a h k) (fun _ _ => zero) n j :=
  let H := h.inv
  let g := pow (sawtoothFactor a h k) n
  let s := sawtooth j
  let c := ((((k.mul H).mul a).mul g).mul H)
  have back : Equivalent (sawtooth ((j.sub Int.one).add Int.one)) s :=
    same_place rationalRingLaws sawtooth (prove intRing intRingLaws (.cons j (Variables.nil
        intRing)) (.add (.sub e0 .one) .one) e0 rfl)
  (eqv_of_certificate (add_congr (equivalent_symm (mul_congr (equivalent_refl c) (sawtooth_right
      j))) (add_congr (equivalent_symm (mul_congr (equivalent_refl c) (sawtooth_left j))) (mul_congr
      (equivalent_refl c) back))) (prove rationalRing rationalRingLaws (.cons g (.cons a (.cons k
      (.cons H (.cons s (.cons (sawtooth (j.add Int.one)) (.cons (sawtooth (j.sub Int.one)) (.cons
      (sawtooth ((j.sub Int.one).add Int.one)) (Variables.nil rationalRing)))))))))
      (.add (.mul (.mul e0 (.sub .one (.mul (.add (.add (.add .one .one) .one) .one) (.mul (.mul e1
      e2) (.mul e3 e3))))) e4) (.add (.mul (.mul (.mul (.mul (.mul e2 e3) e1) e0) e3) e5)
      (.add (.mul (.mul (.mul (.mul (.mul e2 e3) e1) e0) e3) e6)
      (.mul (.mul (.mul (.mul (.mul e2 e3) e1) e0) e3) e4)))) (.add (.add (.add (.mul e0 e4)
      (.mul (.mul e2 e3) (.sub (.mul e1 (.mul (.sub (.mul e0 e5) (.mul e0 e4)) e3)) (.mul e1
      (.mul (.sub (.mul e0 e7) (.mul e0 e6)) e3))))) .zero)
      (.add (.mul (.mul (.mul (.mul (.mul e2 e3) e1) e0) e3) (.neg e4))
      (.add (.mul (.mul (.mul (.mul (.mul e2 e3) e1) e0) e3) (.neg e4))
      (.mul (.mul (.mul (.mul (.mul e2 e3) e1) e0) e3) e7)))) rfl))

/-- **Growth without the condition.** If `2 a k > h²`, the sawtooth starts with absolute value one,
solves the scheme for the increasing flux `a p`, and its absolute value grows in each step by the
factor `4 a k / h² - 1`, which is greater than one. -/
theorem flow_unstable (hh : Lt zero h) (large : Lt (h.mul h) (((one.add one).mul a).mul k)) :
    let c := (((((one.add one).add one).add one).mul ((a.mul k).mul (h.inv.mul h.inv))).sub one)
    And (Lt one c) (And (∀ j, Equivalent (sawtoothFlow a h k Nat.zero j).abs one)
      (∀ n j, Equivalent (sawtoothFlow a h k n.succ j).abs
        (c.mul (sawtoothFlow a h k n j).abs))) :=
  let H := h.inv
  let c := (((((one.add one).add one).add one).mul ((a.mul k).mul (H.mul H))).sub one)
  have hH : Lt zero H := FiniteRatio.inv_pos_iff.mpr hh
  have unit : Equivalent (h.mul H) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hh)
  have gap : Lt zero (((((one.add one).mul a).mul k).sub (h.mul h)).mul (H.mul H)) :=
    FiniteRatio.mul_pos (FiniteRatio.sub_pos_iff.mpr large) (FiniteRatio.mul_pos hH hH)
  have double := FiniteRatio.add_lt_add_of_lt_of_le gap gap.left
  have hc : Lt one c := FiniteRatio.sub_pos_iff.mp (FiniteRatio.lt_congr
    (prove rationalRing rationalRingLaws (Variables.nil rationalRing) (.add .zero .zero) .zero rfl)
    (eqv_of_certificate (add_congr (equivalent_symm (mul_congr unit unit)) (equivalent_symm
        (mul_congr unit unit))) (prove rationalRing rationalRingLaws (.cons a (.cons k (.cons h
        (.cons H (Variables.nil rationalRing)))))
        (.add (.add (.mul (.sub (.mul (.mul (.add .one .one) e0) e1) (.mul e2 e2)) (.mul e3 e3))
        (.mul (.sub (.mul (.mul (.add .one .one) e0) e1) (.mul e2 e2)) (.mul e3 e3)))
        (.add (.mul (.mul e2 e3) (.mul e2 e3)) (.mul (.mul e2 e3) (.mul e2 e3))))
        (.add (.sub (.sub (.mul (.add (.add (.add .one .one) .one) .one) (.mul (.mul e0 e1) (.mul e3
        e3))) .one) .one) (.add (.mul .one .one) (.mul .one .one))) rfl)) double)
  have hc0 : Le zero c := le_trans FiniteRatio.zero_le_one hc.left
  And.intro hc (And.intro
    (fun j => equivalent_trans (FiniteRatio.abs_congr (FiniteRatio.one_mul _)) (abs_sawtooth j))
    (fun n j =>
      let g := pow (sawtoothFactor a h k) n
      let s := sawtooth j
      equivalent_trans (FiniteRatio.abs_congr
        (prove rationalRing rationalRingLaws (.cons g (.cons a (.cons k (.cons H (.cons s
            (Variables.nil rationalRing)))))) (.mul (.mul e0 (.sub .one (.mul (.add (.add (.add .one
            .one) .one) .one) (.mul (.mul e1 e2) (.mul e3 e3))))) e4)
            (.neg (.mul (.sub (.mul (.add (.add (.add .one .one) .one) .one) (.mul (.mul e1 e2)
            (.mul e3 e3))) .one) (.mul e0 e4))) rfl))
        (equivalent_trans (FiniteRatio.abs_neg _) (FiniteRatio.abs_mul_of_nonneg_left hc0 _))))

/-- **The condition on the steps is necessary and sufficient.** Let `h > 0` and `a, k ≥ 0`. The
maximum of the difference of two solutions never grows, for any increasing flux with a slope of at
most `a`, if and only if `2 a k ≤ h²`. -/
theorem flow_contraction_iff (hh : Lt zero h) (hk : Le zero k) (ha : Le zero a) :
    Iff (∀ A : FiniteRatio → FiniteRatio, SlopeWithin a A → ∀ u v : Nat → Int → FiniteRatio,
        (∀ n j, FlowStep h k (fun _ _ => A) u (fun _ _ => zero) n j) →
        (∀ n j, FlowStep h k (fun _ _ => A) v (fun _ _ => zero) n j) →
        ∀ m, (∀ j, Le ((u Nat.zero j).sub (v Nat.zero j)).abs m) →
          ∀ n j, Le ((u n j).sub (v n j)).abs m)
      (Le (((one.add one).mul a).mul k) (h.mul h)) :=
  Iff.intro
    (fun stable => (FiniteRatio.lt_or_le (h.mul h) (((one.add one).mul a).mul k)).elim
      (fun large =>
        have grow := flow_unstable hh large
        let u := sawtoothFlow a h k
        have rest (x : FiniteRatio) : Equivalent (x.sub zero).abs x.abs :=
          FiniteRatio.abs_congr (prove rationalRing rationalRingLaws (.cons x (Variables.nil
              rationalRing)) (.sub e0 .zero) e0 rfl)
        have small : Le (u Nat.one Int.zero).abs one :=
          le_trans (ge_of_equivalent (rest _)) (stable (fun p => a.mul p) (slopeWithin_linear ha) u
            (fun _ _ => zero) (sawtoothFlow_step a h k)
            (fun _ _ => prove rationalRing rationalRingLaws (.cons k (.cons h.inv (.cons a
                (Variables.nil rationalRing)))) .zero (.add (.add .zero (.mul (.mul e0 e1)
                (.sub (.mul e2 (.mul (.sub .zero .zero) e1)) (.mul e2 (.mul (.sub .zero .zero)
                e1))))) .zero) rfl) one
            (fun j => le_of_equivalent (equivalent_trans (rest _) (grow.right.left j)))
            Nat.one Int.zero)
        have large : Lt one (u Nat.one Int.zero).abs :=
          FiniteRatio.lt_congr (equivalent_refl one)
            (equivalent_symm (equivalent_trans (grow.right.right Nat.zero Int.zero)
              (equivalent_trans (mul_congr (equivalent_refl _) (grow.right.left Int.zero))
                (rationalRingLaws.mul_one _)))) grow.left
        False.elim (FiniteRatio.lt_iff_not_le.mp large small))
      (fun le => le))
    (fun steps A hA _ _ hu hv _ start => flow_contraction (A := fun _ _ => A) hh hk steps
      (fun _ _ => hA) hu hv start)

/-! ### The condition for a single flux -/

/-- The solution of the scheme without sources for the flux `A` and the initial values `w`. -/
def flowSolution (h k : FiniteRatio) (A : FiniteRatio → FiniteRatio) (w : Int → FiniteRatio)
    (n : Nat) : Int → FiniteRatio :=
  Nat.rec (motive := fun _ => Int → FiniteRatio) w (fun _ y j => (((y j).add ((k.mul h.inv).mul
      ((A (((y (j.add Int.one)).sub (y j)).mul h.inv)).sub
      (A (((y ((j.sub Int.one).add Int.one)).sub (y (j.sub Int.one))).mul h.inv))))).add zero)) n

/-- **What the maximum principle demands of one flux.** Let `A` be increasing with a bounded slope.
If the maximum of the difference of two solutions with the flux `A` never grows, then
`k (A(s) - A(-s)) ≤ s h²` for all `s ≥ 0`. -/
theorem flux_le_of_contraction {A : FiniteRatio → FiniteRatio} (hA : SlopeWithin a A)
    (hh : Lt zero h)
    (stable : ∀ u v : Nat → Int → FiniteRatio,
      (∀ n j, FlowStep h k (fun _ _ => A) u (fun _ _ => zero) n j) →
      (∀ n j, FlowStep h k (fun _ _ => A) v (fun _ _ => zero) n j) →
      ∀ m, (∀ j, Le ((u Nat.zero j).sub (v Nat.zero j)).abs m) → ∀ n j, Le ((u n j).sub (v n j)).abs
          m)
    {s : FiniteRatio} (hs : Le zero s) : Le (k.mul ((A s).sub (A (s).neg))) (s.mul (h.mul h)) :=
  let H := h.inv
  let c := ((s.mul h).mul oneHalf)
  let w := fun (j : Int) => (c.mul (sawtooth j))
  let u := flowSolution h k A w
  let x := (((w (Int.zero.add Int.one)).sub (w (Int.zero))).mul H)
  let y := (((w ((Int.zero.sub Int.one).add Int.one)).sub (w (Int.zero.sub Int.one))).mul H)
  have hc : Le zero c := mul_nonneg (mul_nonneg hs hh.left) oneHalf_pos.left
  have unit : Equivalent (h.mul H) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hh)
  have whole : Equivalent ((c.add c).mul H) s :=
    eqv_of_certificate (add_congr (mul_congr (equivalent_refl ((s.mul h).mul H)) oneHalf_add)
        (mul_congr (equivalent_refl s) unit)) (prove rationalRing rationalRingLaws (.cons s (.cons h
        (.cons oneHalf (.cons H (Variables.nil rationalRing)))))
        (.add (.mul (.add (.mul (.mul e0 e1) e2) (.mul (.mul e0 e1) e2)) e3)
        (.add (.mul (.mul (.mul e0 e1) e3) .one) (.mul e0 .one))) (.add e0
        (.add (.mul (.mul (.mul e0 e1) e3) (.add e2 e2)) (.mul e0 (.mul e1 e3)))) rfl)
  have hx : Equivalent x s.neg :=
    eqv_of_certificate (add_congr (mul_congr (equivalent_refl (c.mul H)) (sawtooth_right Int.zero))
        (equivalent_symm whole)) (prove rationalRing rationalRingLaws (.cons c (.cons (sawtooth
        (Int.zero.add Int.one)) (.cons H (.cons s (Variables.nil rationalRing)))))
        (.add (.mul (.sub (.mul e0 e1) (.mul e0 .one)) e2) (.add (.mul (.mul e0 e2) (.neg .one))
        (.mul (.add e0 e0) e2))) (.add (.neg e3) (.add (.mul (.mul e0 e2) e1) e3)) rfl)
  have hy : Equivalent y s :=
    eqv_of_certificate (add_congr (equivalent_symm (mul_congr (equivalent_refl (c.mul H))
        (sawtooth_left Int.zero))) whole) (prove rationalRing rationalRingLaws (.cons c (.cons
        (sawtooth (Int.zero.sub Int.one)) (.cons H (.cons s (Variables.nil rationalRing)))))
        (.add (.mul (.sub (.mul e0 .one) (.mul e0 e1)) e2) (.add (.mul (.mul e0 e2) e1) e3))
        (.add e3 (.add (.mul (.mul e0 e2) (.neg .one)) (.mul (.add e0 e0) e2))) rfl)
  have start (j : Int) : Le ((w j).sub zero).abs c :=
    abs_le_congr (prove rationalRing rationalRingLaws (.cons c (.cons (sawtooth j) (Variables.nil
        rationalRing))) (.mul e0 e1) (.sub (.mul e0 e1) .zero) rfl) (le_of_equivalent
      (equivalent_trans (FiniteRatio.abs_mul_of_nonneg_left hc _) (equivalent_trans
        (mul_congr (equivalent_refl c) (abs_sawtooth j)) (rationalRingLaws.mul_one c))))
  have small : Le ((((c.mul one).add ((k.mul H).mul ((A x).sub (A y)))).add zero).sub zero).abs c :=
    stable u (fun _ _ => zero) (fun _ _ => equivalent_refl _)
      (fun _ _ =>
        let b := A ((zero.sub zero).mul H)
        (prove rationalRing rationalRingLaws (.cons k (.cons H (.cons b (Variables.nil
            rationalRing)))) .zero (.add (.add .zero (.mul (.mul e0 e1) (.sub e2 e2))) .zero) rfl))
            c start Nat.one Int.zero
  let D := ((A s).sub (A (s).neg))
  have change : Equivalent ((A x).sub (A y)) D.neg := equivalent_trans
    (rationalRingLaws.sub_congr (hA.congr hx) (hA.congr hy)) (prove rationalRing rationalRingLaws
        (.cons (A (s).neg) (.cons (A s) (Variables.nil rationalRing))) (.sub e0 e1) (.neg (.sub e1
        e0)) rfl)
  have bound : Le ((k.mul H).mul D) (c.add c) := le_of_certificate (add_le_add (neg_le_of_abs_le
      small) (le_of_equivalent (mul_congr (equivalent_refl (k.mul H)) change))) (prove rationalRing
      rationalRingLaws (.cons k (.cons H (.cons D (.cons c (.cons (A x) (.cons (A y) (Variables.nil
      rationalRing))))))) (.add (.mul (.mul e0 e1) e2) (.add e3 (.mul (.mul e0 e1) (.neg e2))))
      (.add (.add e3 e3) (.add (.neg (.sub (.add (.add (.mul e3 .one) (.mul (.mul e0 e1) (.sub e4
      e5))) .zero) .zero)) (.mul (.mul e0 e1) (.sub e4 e5)))) rfl)
  (le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left hh.left bound) (add_le_add
      (ge_of_equivalent (mul_congr unit (equivalent_refl (k.mul D)))) (le_of_equivalent (mul_congr
      (equivalent_refl (s.mul (h.mul h))) oneHalf_add)))) (prove rationalRing rationalRingLaws
      (.cons k (.cons D (.cons h (.cons s (.cons oneHalf (.cons H (Variables.nil rationalRing)))))))
      (.add (.mul e0 e1) (.add (.mul e2 (.add (.mul (.mul e3 e2) e4) (.mul (.mul e3 e2) e4)))
      (.add (.mul (.mul e2 e5) (.mul e0 e1)) (.mul (.mul e3 (.mul e2 e2)) .one)))) (.add (.mul e3
      (.mul e2 e2)) (.add (.mul e2 (.mul (.mul e0 e5) e1)) (.add (.mul .one (.mul e0 e1))
      (.mul (.mul e3 (.mul e2 e2)) (.add e4 e4))))) rfl))

end Omega.GridScheme
