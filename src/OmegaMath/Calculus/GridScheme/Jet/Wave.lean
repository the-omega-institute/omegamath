/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Wave.Residual
public import OmegaMath.Calculus.GridScheme.Wave.Instability
public import OmegaMath.Calculus.GridScheme.Jet.Scheme

/-!
Omega original.

The jet scheme of the semilinear wave equation `u_tt = u_xx + f(u)`. It takes the jet `b` of three
neighbouring values in time and the jet `a` of three neighbouring values in place, and it demands
`2 b₂ = 2 a₂ + f(u)`. This is the classical scheme with second differences, written in other
coordinates. For equal steps the two equations are equivalent at every grid point, and so are the
two first steps. All bounds of the classical scheme therefore hold for the jet scheme without a
change of the constants, and the jet form adds no new estimate.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_trans le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

variable {h k T P Q K : FiniteRatio} {f : Nat → Int → FiniteRatio → FiniteRatio}
  {u v : Nat → Int → FiniteRatio} {p q : Nat → Int → Nat → FiniteRatio}

/-- The jet in time of the values at the times `n`, `n + 1`, `n + 2` at the place `j`, for the time
step `k`. -/
def timeJet (k : FiniteRatio) (u : Nat → Int → FiniteRatio) (n : Nat) (j : Int) :
    RingJet2 FiniteRatio :=
  threeJet rationalRing (halfInv k) (u n j) (u n.succ j) (u n.succ.succ j)

/-- The equation `2 b₂ = 2 a₂ + f(u)` of the jet scheme with the centre `(n + 1, j)`. Here `b` is
the jet in time with the step `k`, and `a` is the jet in place with the step `h`. -/
def JetWaveStep (h k : FiniteRatio) (f : Nat → Int → FiniteRatio → FiniteRatio)
    (u : Nat → Int → FiniteRatio) (n : Nat) (j : Int) : Prop :=
  Equivalent ((timeJet k u n j).j2.add (timeJet k u n j).j2)
    (((gridJet h u n.succ j).j2.add (gridJet h u n.succ j).j2).add (f n.succ j (u n.succ j)))

/-- The first step of the jet scheme with the initial velocity `w`: the value at the time `k` of the
jet in time whose coefficients are the initial value, the initial velocity and `a₂ + f(u) / 2`. -/
def JetWaveStart (h k : FiniteRatio) (f : Nat → Int → FiniteRatio → FiniteRatio)
    (w : Int → FiniteRatio) (u : Nat → Int → FiniteRatio) (i : Int) : Prop :=
  Equivalent (u Nat.one i) (jetValue rationalRing ⟨u Nat.zero i, w i,
    ((gridJet h u Nat.zero i).j2.add ((f Nat.zero i (u Nat.zero i)).mul oneHalf))⟩ k)

/-- Twice the second coefficient of a jet of three values is the second difference divided by the
square of the step. -/
theorem threeJet_second (h x y z : FiniteRatio) :
    let a := threeJet rationalRing (halfInv h) x y z
    Equivalent (a.j2.add a.j2) (((z.sub y).add (x.sub y)).mul (h.inv.mul h.inv)) :=
  let g := halfInv h
  let H := h.inv
  let d := ((z.sub y).add (x.sub y))
  (eqv_of_certificate (mul_congr (equivalent_refl d) (mul_congr (halfInv_double h) (halfInv_double
      h))) (prove rationalRing rationalRingLaws (.cons d (.cons g (.cons H (Variables.nil
      rationalRing)))) (.add (.add (.mul e0 (.add (.mul e1 e1) (.mul e1 e1))) (.mul e0
      (.add (.mul e1 e1) (.mul e1 e1)))) (.mul e0 (.mul e2 e2))) (.add (.mul e0 (.mul e2 e2))
      (.mul e0 (.mul (.add e1 e1) (.add e1 e1)))) rfl))

/-- **The jet scheme of the wave equation is the classical scheme.** Let `h` and `k` be positive.
The equation `2 b₂ = 2 a₂ + f(u)` holds if and only if the second difference in time is `(k / h)²`
times the second difference in place plus `k² f(u)`. -/
theorem jetWaveStep_iff (hk : Lt zero k) (n : Nat) (j : Int) :
    Iff (JetWaveStep h k f u n j)
      (Equivalent ((u n.succ.succ j).add (u n j))
        ((((u n.succ j).add (u n.succ j)).add (((k.mul h.inv).mul (k.mul h.inv)).mul
            (((u n.succ (j.add Int.one)).add (u n.succ (j.sub Int.one))).sub ((u n.succ j).add
            (u n.succ j))))).add ((k.mul k).mul (f n.succ j (u n.succ j))))) :=
  let H := h.inv
  let L := k.inv
  let x := u n j
  let y := u n.succ j
  let z := u n.succ.succ j
  let l := u n.succ (j.sub Int.one)
  let r := u n.succ (j.add Int.one)
  let s := f n.succ j y
  let b := (timeJet k u n j).j2
  let a := (gridJet h u n.succ j).j2
  have unit : Equivalent ((k.mul L).mul (k.mul L)) (one.mul one) :=
    have e : Equivalent (k.mul L) one :=
      FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hk)
    mul_congr e e
  have time : Equivalent (b.add b) (((z.sub y).add (x.sub y)).mul (L.mul L)) := threeJet_second k x
      y z
  have place : Equivalent (a.add a) (((r.sub y).add (l.sub y)).mul (H.mul H)) := threeJet_second h l
      y r
  Iff.intro
    (fun e =>
      have e : Equivalent (((z.sub y).add (x.sub y)).mul (L.mul L)) ((((r.sub y).add (l.sub y)).mul
          (H.mul H)).add s) :=
        equivalent_trans (equivalent_symm time)
          (equivalent_trans e (add_congr place (equivalent_refl s)))
      (eqv_of_certificate (add_congr (mul_congr (equivalent_refl (k.mul k)) e) (equivalent_symm
          (mul_congr (equivalent_refl ((z.sub y).add (x.sub y))) unit))) (prove rationalRing
          rationalRingLaws (.cons z (.cons x (.cons k (.cons r (.cons y (.cons l (.cons H (.cons s
          (.cons L (Variables.nil rationalRing)))))))))) (.add (.add e0 e1) (.add (.mul (.mul e2 e2)
          (.add (.mul (.add (.sub e3 e4) (.sub e5 e4)) (.mul e6 e6)) e7)) (.mul (.add (.sub e0 e4)
          (.sub e1 e4)) (.mul (.mul e2
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) (.mul e2
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
          (.add (.add (.add (.add e4 e4) (.mul (.mul (.mul e2 e6) (.mul e2 e6)) (.sub (.add e3 e5)
          (.add e4 e4)))) (.mul (.mul e2 e2) e7)) (.add (.mul (.mul e2 e2) (.mul (.add (.sub e0 e4)
          (.sub e1 e4)) (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.mul (.add (.sub e0 e4) (.sub e1 e4)) (.mul .one .one)))) rfl)))
    (fun e =>
      have e : Equivalent (z.add x)
          (((y.add y).add (((k.mul H).mul (k.mul H)).mul ((r.add l).sub (y.add y)))).add
              ((k.mul k).mul s)) := e
      have back : Equivalent (((z.sub y).add (x.sub y)).mul (L.mul L))
          ((((r.sub y).add (l.sub y)).mul (H.mul H)).add s) :=
        eqv_of_certificate (add_congr (mul_congr (equivalent_refl (L.mul L)) e) (mul_congr
            (equivalent_refl ((((r.sub y).add (l.sub y)).mul (H.mul H)).add s)) unit)) (prove
            rationalRing rationalRingLaws (.cons z (.cons y (.cons x (.cons L (.cons k (.cons H
            (.cons r (.cons l (.cons s (Variables.nil rationalRing))))))))))
            (.add (.mul (.add (.sub e0 e1) (.sub e2 e1)) (.mul e3 e3)) (.add (.mul (.mul e3 e3)
            (.add (.add (.add e1 e1) (.mul (.mul (.mul e4 e5) (.mul e4 e5)) (.sub (.add e6 e7)
            (.add e1 e1)))) (.mul (.mul e4 e4)
            (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
            (.mul (.add (.mul (.add (.sub e6 e1) (.sub e7 e1)) (.mul e5 e5))
            (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) (.mul .one
            .one)))) (.add (.add (.mul (.add (.sub e6 e1) (.sub e7 e1)) (.mul e5 e5))
            (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
            (.add (.mul (.mul e3 e3) (.add e0 e2)) (.mul (.add (.mul (.add (.sub e6 e1) (.sub e7
            e1)) (.mul e5 e5)) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
            .zero)))))))))) (.mul (.mul e4 e3) (.mul e4 e3))))) rfl)
      equivalent_trans time (equivalent_trans back
        (add_congr (equivalent_symm place) (equivalent_refl s))))

/-- Without a source the jet scheme is the classical scheme with the ratio `ρ = (k / h)²`. -/
theorem jetWaveStep_ratio (hk : Lt zero k) (n : Nat) (j : Int) :
    Iff (JetWaveStep h k (fun _ _ _ => zero) u n j)
      (RatioStep rationalRing ((k.mul h.inv).mul (k.mul h.inv)) u n j) :=
  let H := h.inv
  let y := u n.succ j
  let l := u n.succ (j.sub Int.one)
  let r := u n.succ (j.add Int.one)
  have same : Equivalent (((y.add y).add (((k.mul H).mul (k.mul H)).mul ((r.add l).sub (y.add
      y)))).add ((k.mul k).mul zero))
      ((y.add y).add (((k.mul H).mul (k.mul H)).mul ((r.add l).sub (y.add y)))) :=
    prove rationalRing rationalRingLaws (.cons y (.cons k (.cons H (.cons r (.cons l (Variables.nil
        rationalRing)))))) (.add (.add (.add e0 e0) (.mul (.mul (.mul e1 e2) (.mul e1 e2))
        (.sub (.add e3 e4) (.add e0 e0)))) (.mul (.mul e1 e1) .zero)) (.add (.add e0 e0)
        (.mul (.mul (.mul e1 e2) (.mul e1 e2)) (.sub (.add e3 e4) (.add e0 e0)))) rfl
  have base := jetWaveStep_iff (h := h) (f := fun _ _ _ => zero) (u := u) hk n j
  Iff.intro (fun e => equivalent_trans (base.mp e) same)
    (fun e => base.mpr (equivalent_trans e (equivalent_symm same)))

/-- **Equal steps.** For equal steps in time and place the jet scheme is the classical scheme
`u(n + 2, j) = u(n + 1, j + 1) + u(n + 1, j - 1) - u(n, j) + h² f(u(n + 1, j))`. -/
theorem jetWaveStep_semilinear (hh : Lt zero h) (n : Nat) (j : Int) :
    Iff (JetWaveStep h h f u n j) (SemilinearStep h f u n j) :=
  let H := h.inv
  let x := u n j
  let y := u n.succ j
  let z := u n.succ.succ j
  let l := u n.succ (j.sub Int.one)
  let r := u n.succ (j.add Int.one)
  let s := f n.succ j y
  let m := ((r.add l).sub (y.add y))
  have e : Equivalent (h.mul H) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hh)
  have unit : Equivalent (m.mul ((h.mul H).mul (h.mul H))) (m.mul (one.mul one)) :=
    mul_congr (equivalent_refl m) (mul_congr e e)
  have base := jetWaveStep_iff (h := h) (f := f) (u := u) hh n j
  Iff.intro
    (fun g =>
      have g : Equivalent (z.add x)
        (((y.add y).add (((h.mul H).mul (h.mul H)).mul ((r.add l).sub (y.add y)))).add
            ((h.mul h).mul s)) := base.mp g
      (eqv_of_certificate (add_congr g unit) (prove rationalRing rationalRingLaws (.cons z (.cons y
          (.cons h (.cons H (.cons r (.cons l (.cons s (.cons x (Variables.nil rationalRing)))))))))
          (.add e0 (.add (.add (.add (.add e1 e1) (.mul (.mul (.mul e2 e3) (.mul e2 e3))
          (.sub (.add e4 e5) (.add e1 e1)))) (.mul (.mul e2 e2) e6)) (.mul (.sub (.add e4 e5)
          (.add e1 e1)) (.mul .one .one)))) (.add (.add (.sub (.add e4 e5) e7) (.mul (.mul e2 e2)
          e6)) (.add (.add e0 e7) (.mul (.sub (.add e4 e5) (.add e1 e1)) (.mul (.mul e2 e3) (.mul e2
          e3))))) rfl)))
    (fun g =>
      have g : Equivalent z (((r.add l).sub x).add ((h.mul h).mul s)) := g
      base.mpr (eqv_of_certificate (add_congr g (equivalent_symm unit)) (prove rationalRing
          rationalRingLaws (.cons z (.cons x (.cons r (.cons l (.cons h (.cons s (.cons y (.cons H
          (Variables.nil rationalRing))))))))) (.add (.add e0 e1) (.add (.add (.sub (.add e2 e3) e1)
          (.mul (.mul e4 e4) e5)) (.mul (.sub (.add e2 e3) (.add e6 e6)) (.mul (.mul e4 e7) (.mul e4
          e7))))) (.add (.add (.add (.add e6 e6) (.mul (.mul (.mul e4 e7) (.mul e4 e7))
          (.sub (.add e2 e3) (.add e6 e6)))) (.mul (.mul e4 e4) e5)) (.add e0 (.mul (.sub (.add e2
          e3) (.add e6 e6)) (.mul .one .one)))) rfl)))

/-- **The first step.** For equal steps the first step of the jet scheme is the first step of the
classical scheme. -/
theorem jetWaveStart_semilinear (hh : Lt zero h) (w : Int → FiniteRatio) (i : Int) :
    Iff (JetWaveStart h h f w u i) (SemilinearStart h f w u i) :=
  let g := halfInv h
  let y := u Nat.zero i
  let l := u Nat.zero (i.sub Int.one)
  let r := u Nat.zero (i.add Int.one)
  let c := w i
  let s := f Nat.zero i y
  let o := oneHalf
  have unit : Equivalent ((h.add h).mul g) one := halfInv_unit hh
  have ho : Equivalent (o.add o) one := oneHalf_add
  have same : Equivalent
      ((y.add (c.mul h)).add (((((r.sub y).add (l.sub y)).mul ((g.mul g).add (g.mul g))).add (s.mul
          o)).mul (h.mul h)))
      ((((r.add l).mul o).add (h.mul c)).add (((h.mul h).mul s).mul o)) :=
    eqv_of_certificate (add_congr (mul_congr (equivalent_refl (((r.sub y).add (l.sub y)).mul o))
        (mul_congr unit unit)) (add_congr (equivalent_symm (mul_congr (equivalent_refl
        ((((r.sub y).add (l.sub y)).mul ((g.mul g).add (g.mul g))).mul (h.mul h))) ho))
        (equivalent_symm (mul_congr (equivalent_refl y) ho)))) (prove rationalRing rationalRingLaws
        (.cons y (.cons c (.cons h (.cons r (.cons l (.cons g (.cons s (.cons o (Variables.nil
        rationalRing))))))))) (.add (.add (.add e0 (.mul e1 e2))
        (.mul (.add (.mul (.add (.sub e3 e0) (.sub e4 e0)) (.add (.mul e5 e5) (.mul e5 e5)))
        (.mul e6 e7)) (.mul e2 e2))) (.add (.mul (.mul (.add (.sub e3 e0) (.sub e4 e0)) e7)
        (.mul .one .one)) (.add (.mul (.mul (.mul (.add (.sub e3 e0) (.sub e4 e0)) (.add (.mul e5
        e5) (.mul e5 e5))) (.mul e2 e2)) (.add e7 e7)) (.mul e0 (.add e7 e7)))))
        (.add (.add (.add (.mul (.add e3 e4) e7) (.mul e2 e1)) (.mul (.mul (.mul e2 e2) e6) e7))
        (.add (.mul (.mul (.add (.sub e3 e0) (.sub e4 e0)) e7) (.mul (.mul (.add e2 e2) e5)
        (.mul (.add e2 e2) e5))) (.add (.mul (.mul (.mul (.add (.sub e3 e0) (.sub e4 e0))
        (.add (.mul e5 e5) (.mul e5 e5))) (.mul e2 e2)) .one) (.mul e0 .one)))) rfl)
  Iff.intro (fun e => equivalent_trans e same) (fun e => equivalent_trans e (equivalent_symm same))

/-! ### The bounds of the classical scheme -/

/-- **Second order of the jet scheme of the semilinear wave equation.** Let the steps in time and
place be equal to `h > 0`, let `f` be Lipschitz with the constant `L`, and let `v` be samples of a
solution with fourth-order Taylor bounds. With exact initial values and velocities the error of the
jet scheme at all grid points with `n h ≤ T` is at most `C(T, L) (N + 2 P + 2 Q + K) h²`. This is
the bound of the classical scheme. -/
theorem jetWave_second_order {L N : FiniteRatio} {w : Int → FiniteRatio}
    (hL : Le zero L) (hh : Lt zero h) (nonneg : Le zero (((P.add P).add (Q.add Q)).add K))
    (samples : WaveSamples h T P Q K f v p q)
    (third : ∀ i, Le (p Nat.zero i Nat.one.succ.succ).abs N)
    (values : ∀ i, Equivalent (u Nat.zero i) (v Nat.zero i))
    (velocities : ∀ i, Equivalent (w i) (p Nat.zero i Nat.one))
    (lipschitz : ∀ m i x y, Le ((f m i x).sub (f m i y)).abs (L.mul (x.sub y).abs))
    (first : ∀ i, JetWaveStart h h f w u i)
    (scheme : ∀ m : Nat, Le ((ofNat m.succ.succ).mul h) T → ∀ i, JetWaveStep h h f u m i) :
    ∀ n : Nat, Le ((ofNat n).mul h) T → ∀ j, Le ((u n j).sub (v n j)).abs
      (((semilinearConstant T L).mul (N.add (((P.add P).add (Q.add Q)).add K))).mul (h.mul h)) :=
  semilinear_second_order_constant hL hh.left nonneg samples third values velocities lipschitz
    (fun i => (jetWaveStart_semilinear hh w i).mp (first i))
    (fun m hm i => (jetWaveStep_semilinear hh m i).mp (scheme m hm i))

/-- **Conservation of energy.** On a grid of period `N` in place a solution of the jet scheme of
`u_tt = u_xx` with the steps `k` in time and `h` in place has the same energy at all times. -/
theorem jetWave_energy {N : Nat} (hk : Lt zero k)
    (scheme : ∀ n j, JetWaveStep h k (fun _ _ _ => zero) u n j)
    (start : Periodic rationalRing N (u Nat.zero)) (next : Periodic rationalRing N (u Nat.one))
    (n : Nat) :
    let ρ := ((k.mul h.inv).mul (k.mul h.inv))
    Equivalent (energy rationalRing ρ u N n) (energy rationalRing ρ u N Nat.zero) :=
  energy_conserved rationalRingLaws (fun n j => (jetWaveStep_ratio hk n j).mp (scheme n j)) start
    next n

/-- **The condition on the steps.** Let `h` and `k` be positive, and let the period `2 m` be
positive. There is a constant `C` such that for all solutions of the jet scheme of `u_tt = u_xx`
with this period and for all times the size of the levels is at most `C` times the initial size if
and only if `k < h`. -/
theorem jetWave_bounded_iff (hh : Lt zero h) (hk : Lt zero k) {m : Nat}
    (hm : Nat.lt Nat.zero m) :
    let ρ := ((k.mul h.inv).mul (k.mul h.inv))
    Iff (Exists (fun C : FiniteRatio => ∀ u : Nat → Int → FiniteRatio,
        (∀ n j, JetWaveStep h k (fun _ _ _ => zero) u n j) →
        Periodic rationalRing (m.add m) (u Nat.zero) →
        Periodic rationalRing (m.add m) (u Nat.one) →
        ∀ n, Le (levelSize ρ u (m.add m) n) (C.mul (levelSize ρ u (m.add m) Nat.zero))))
      (Lt k h) :=
  let H := h.inv
  let c := (k.mul H)
  let ρ := (c.mul c)
  have hH : Lt zero H := FiniteRatio.inv_pos_iff.mpr hh
  have unit : Equivalent (h.mul H) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hh)
  have hc : Lt zero c := FiniteRatio.mul_pos hk hH
  have steps : Iff (Lt ρ one) (Lt k h) := Iff.intro
    (fun l => (FiniteRatio.lt_or_le k h).elim (fun g => g) (fun g =>
      have large : Le one c :=
        le_trans (ge_of_equivalent unit) (mul_le_mul_of_nonneg_right hH.left g)
      (FiniteRatio.lt_iff_not_le.mp l (le_trans large (le_trans
        (le_of_equivalent (prove rationalRing rationalRingLaws (.cons c (Variables.nil
            rationalRing)) e0 (.mul e0 .one) rfl)) (mul_le_mul_of_nonneg_left hc.left
            large)))).elim))
    (fun l =>
      have small : Lt c one := FiniteRatio.lt_congr (prove rationalRing rationalRingLaws (.cons H
          (.cons k (Variables.nil rationalRing))) (.mul e0 e1) (.mul e1 e0) rfl)
        (equivalent_trans (FiniteRatio.mul_comm H h) unit) (FiniteRatio.mul_lt_mul_of_pos_left hH l)
      FiniteRatio.lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_left hc.left small.left)
        (le_of_equivalent (prove rationalRing rationalRingLaws (.cons c (Variables.nil
            rationalRing)) (.mul e0 .one) e0 rfl))) small)
  Iff.trans (Iff.intro
    (fun e => e.elim (fun C g => Exists.intro C (fun u s =>
      g u (fun n j => (jetWaveStep_ratio hk n j).mpr (s n j)))))
    (fun e => e.elim (fun C g => Exists.intro C (fun u s =>
      g u (fun n j => (jetWaveStep_ratio hk n j).mp (s n j))))))
    (Iff.trans (levelSize_bounded_iff (square_nonneg c) hm) steps)

end Omega.GridScheme
