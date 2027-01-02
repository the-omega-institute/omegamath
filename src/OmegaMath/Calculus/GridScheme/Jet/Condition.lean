/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Jet.Curvature

/-!
Omega original.

For one step, and without any knowledge of the second solution, the conditions of the error bound
for the jet scheme of the curvature flow cannot be weakened. For `2 k > h²` the sawtooth with an
arbitrarily small initial amplitude grows exponentially. For `G E + (G h)² > 1` two solutions with a
distance of at most `E`, one of them a parabola with the second coefficient `-G`, have a larger
distance after one step. So both conditions of the theorem on the error are necessary for one step,
and together they are sufficient. In contrast to the scheme in divergence form, no pair of steps
keeps the distance of two arbitrary solutions from growing. The bound `m + n k τ` of the error is
attained for solutions with every curvature.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat pow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

variable {h k G E c : FiniteRatio}

/-! ### The sawtooth -/

/-- The values `c (1 - 4 k / h²)^n (-1)^j`. -/
def jetSawtooth (h k c : FiniteRatio) (n : Nat) (j : Int) : FiniteRatio :=
  c.mul (sawtoothFlow one h k n j)

/-- **An exact solution of the jet scheme.** The values `c (1 - 4 k / h²)^n (-1)^j` solve the jet
scheme of the curvature flow. Their slopes `a₁` are zero, and their second coefficients `a₂` are
not zero for `c ≠ 0`. -/
theorem jetSawtooth_step (h k c : FiniteRatio) (n : Nat) (j : Int) :
    JetStep h k curvatureJetRate (jetSawtooth h k c) n j :=
  let H := h.inv
  let g := halfInv h
  let p := pow (sawtoothFactor one h k) n
  let s := sawtooth j
  let x := sawtooth (j.sub Int.one)
  let z := sawtooth (j.add Int.one)
  have ex : Equivalent x s.neg := sawtooth_left j
  have ez : Equivalent z s.neg := sawtooth_right j
  have double : Equivalent (g.add g) H := halfInv_double h
  have first : Equivalent (((c.mul (p.mul z)).sub (c.mul (p.mul x))).mul g) zero :=
    eqv_of_certificate (add_congr (mul_congr (equivalent_refl ((c.mul p).mul g)) ez)
        (equivalent_symm (mul_congr (equivalent_refl ((c.mul p).mul g)) ex))) (prove rationalRing
        rationalRingLaws (.cons c (.cons p (.cons z (.cons x (.cons g (.cons s (Variables.nil
        rationalRing))))))) (.add (.mul (.sub (.mul e0 (.mul e1 e2)) (.mul e0 (.mul e1 e3))) e4)
        (.add (.mul (.mul (.mul e0 e1) e4) (.neg e5)) (.mul (.mul (.mul e0 e1) e4) e3))) (.add .zero
        (.add (.mul (.mul (.mul e0 e1) e4) e2) (.mul (.mul (.mul e0 e1) e4) (.neg e5)))) rfl)
  have second : Equivalent
      ((((c.mul (p.mul z)).sub (c.mul (p.mul s))).add ((c.mul (p.mul x)).sub (c.mul (p.mul s)))).mul
          ((g.mul g).add (g.mul g)))
      ((((c.mul p).mul s).mul (H.mul H)).add (((c.mul p).mul s).mul (H.mul H))).neg :=
    let w := ((c.mul p).mul ((g.mul g).add (g.mul g)))
    let t := (((c.mul p).mul s).add ((c.mul p).mul s))
    (eqv_of_certificate (add_congr (mul_congr (equivalent_refl w) ez) (add_congr (mul_congr
        (equivalent_refl w) ex) (equivalent_symm (mul_congr (equivalent_refl t) (mul_congr double
        double))))) (prove rationalRing rationalRingLaws (.cons c (.cons p (.cons z (.cons s (.cons
        x (.cons g (.cons H (Variables.nil rationalRing))))))))
        (.add (.mul (.add (.sub (.mul e0 (.mul e1 e2)) (.mul e0 (.mul e1 e3))) (.sub (.mul e0
        (.mul e1 e4)) (.mul e0 (.mul e1 e3)))) (.add (.mul e5 e5) (.mul e5 e5)))
        (.add (.mul (.mul (.mul e0 e1) (.add (.mul e5 e5) (.mul e5 e5))) (.neg e3))
        (.add (.mul (.mul (.mul e0 e1) (.add (.mul e5 e5) (.mul e5 e5))) (.neg e3))
        (.mul (.add (.mul (.mul e0 e1) e3) (.mul (.mul e0 e1) e3)) (.mul (.add e5 e5) (.add e5
        e5)))))) (.add (.neg (.add (.mul (.mul (.mul e0 e1) e3) (.mul e6 e6)) (.mul (.mul (.mul e0
        e1) e3) (.mul e6 e6)))) (.add (.mul (.mul (.mul e0 e1) (.add (.mul e5 e5) (.mul e5 e5))) e2)
        (.add (.mul (.mul (.mul e0 e1) (.add (.mul e5 e5) (.mul e5 e5))) e4)
        (.mul (.add (.mul (.mul e0 e1) e3) (.mul (.mul e0 e1) e3)) (.mul e6 e6))))) rfl))
  let d := ((((c.mul p).mul s).mul (H.mul H)).add (((c.mul p).mul s).mul (H.mul H))).neg
  have flat : Equivalent (curvatureRate zero d) (d.add d) :=
    equivalent_trans (prove rationalRing rationalRingLaws (.cons (curvatureRate (zero) d)
        (Variables.nil rationalRing)) e0 (.mul e0 (.add .one (.mul .zero .zero))) rfl)
      (curvatureRate_mul zero d)
  have rate := equivalent_trans (curvatureRate_congr first second) flat
  equivalent_trans (prove rationalRing rationalRingLaws (.cons c (.cons p (.cons k (.cons H (.cons s
      (Variables.nil rationalRing)))))) (.mul e0 (.mul (.mul e1 (.sub .one
      (.mul (.add (.add (.add .one .one) .one) .one) (.mul (.mul .one e2) (.mul e3 e3))))) e4))
      (.add (.mul e0 (.mul e1 e4)) (.mul e2 (.add (.neg (.add (.mul (.mul (.mul e0 e1) e4) (.mul e3
      e3)) (.mul (.mul (.mul e0 e1) e4) (.mul e3 e3)))) (.neg (.add (.mul (.mul (.mul e0 e1) e4)
      (.mul e3 e3)) (.mul (.mul (.mul e0 e1) e4) (.mul e3 e3))))))) rfl)
    (add_congr (equivalent_refl _) (mul_congr (equivalent_refl k) (equivalent_symm rate)))

/-- **Growth without the condition `2 k ≤ h²`.** Let `h > 0` and `2 k > h²`. For every `c ≥ 0` the
solution `c (1 - 4 k / h²)^n (-1)^j` has the absolute value `c` at time zero, and its absolute value
grows in each step by the factor `4 k / h² - 1`, which is greater than one. So no bound of the
initial values, of their slopes or of their curvature prevents the growth. -/
theorem curvatureJet_unstable (hh : Lt zero h) (large : Lt (h.mul h) ((one.add one).mul k)) (hc : Le
    zero c) :
    let q := (((((one.add one).add one).add one).mul ((one.mul k).mul (h.inv.mul h.inv))).sub one)
    And (Lt one q) (And (∀ j, Equivalent (jetSawtooth h k c Nat.zero j).abs c)
      (∀ n j, Equivalent (jetSawtooth h k c n.succ j).abs
        (q.mul (jetSawtooth h k c n j).abs))) :=
  let q := (((((one.add one).add one).add one).mul ((one.mul k).mul (h.inv.mul h.inv))).sub one)
  have grow := flow_unstable (a := one) hh
    (FiniteRatio.lt_congr (equivalent_refl _) (prove rationalRing rationalRingLaws (.cons k
        (Variables.nil rationalRing)) (.mul (.add .one .one) e0) (.mul (.mul (.add .one .one) .one)
        e0) rfl) large)
  have size (n : Nat) (j : Int) : Equivalent (jetSawtooth h k c n j).abs
      (c.mul (sawtoothFlow (one) h k n j).abs) := FiniteRatio.abs_mul_of_nonneg_left hc _
  And.intro grow.left (And.intro
    (fun j => equivalent_trans (size Nat.zero j)
      (equivalent_trans (mul_congr (equivalent_refl c) (grow.right.left j)) (prove rationalRing
          rationalRingLaws (.cons c (Variables.nil rationalRing)) (.mul e0 .one) e0 rfl)))
    (fun n j =>
      let y := (sawtoothFlow one h k n j).abs
      equivalent_trans (size n.succ j)
        (equivalent_trans (mul_congr (equivalent_refl c) (grow.right.right n j))
          (equivalent_trans (prove rationalRing rationalRingLaws (.cons c (.cons q (.cons y
              (Variables.nil rationalRing)))) (.mul e0 (.mul e1 e2)) (.mul e1 (.mul e0 e2)) rfl)
            (mul_congr (equivalent_refl q) (equivalent_symm (size n j)))))))

/-- Zero is a solution of the jet scheme. -/
theorem curvatureJet_zero (h k : FiniteRatio) (n : Nat) (j : Int) :
    JetStep h k curvatureJetRate (fun _ _ => zero) n j :=
  let g := halfInv h
  let W := (one.add (((zero.sub zero).mul g).mul ((zero.sub zero).mul g))).inv
  (prove rationalRing rationalRingLaws (.cons k (.cons g (.cons W (Variables.nil rationalRing))))
      .zero (.add .zero (.mul e0 (.mul (.add (.mul (.add (.sub .zero .zero) (.sub .zero .zero))
      (.add (.mul e1 e1) (.mul e1 e1))) (.mul (.add (.sub .zero .zero) (.sub .zero .zero))
      (.add (.mul e1 e1) (.mul e1 e1)))) e2))) rfl)

/-! ### The bound of the error is attained -/

/-- A shift of a level by a constant changes neither the slope nor the second coefficient. -/
theorem gridJet_shift (h c : FiniteRatio) (w : Nat → Int → FiniteRatio) (n : Nat) (j : Int) :
    let a := gridJet h (fun n i => ((w n i).add c)) n j
    And (Equivalent a.j1 (gridJet h w n j).j1) (Equivalent a.j2 (gridJet h w n j).j2) :=
  let g := halfInv h
  let x := w n (j.sub Int.one)
  let y := w n j
  let z := w n (j.add Int.one)
  And.intro (prove rationalRing rationalRingLaws (.cons z (.cons c (.cons x (.cons g (Variables.nil
      rationalRing))))) (.mul (.sub (.add e0 e1) (.add e2 e1)) e3) (.mul (.sub e0 e2) e3) rfl)
    (prove rationalRing rationalRingLaws (.cons z (.cons c (.cons y (.cons x (.cons g (Variables.nil
        rationalRing)))))) (.mul (.add (.sub (.add e0 e1) (.add e2 e1)) (.sub (.add e3 e1) (.add e2
        e1))) (.add (.mul e4 e4) (.mul e4 e4))) (.mul (.add (.sub e0 e2) (.sub e3 e2))
        (.add (.mul e4 e4) (.mul e4 e4))) rfl)

/-- **The bound of the error is attained for every curvature.** Let `w` solve the jet scheme of the
curvature flow, and let `m, k, τ ≥ 0`. Then `u = w + m` solves it, `v(n) = w(n) - n k τ` satisfies
it up to `k τ`, the jets of `v` and `w` have the same second coefficients, and `|u - v|` is equal to
the bound `m + n k τ` at every grid point. -/
theorem curvatureJet_error_attained {m τ : FiniteRatio} {w : Nat → Int → FiniteRatio}
    (hk : Le zero k) (hm : Le zero m) (hτ : Le zero τ)
    (scheme : ∀ n i, JetStep h k curvatureJetRate w n i) :
    let u : Nat → Int → FiniteRatio := fun n i => ((w n i).add m)
    let v : Nat → Int → FiniteRatio := fun n i => ((w n i).add (((ofNat n).mul k).mul τ).neg)
    And (∀ n i, JetStep h k curvatureJetRate u n i)
      (And (∀ n i, JetResidual h k τ curvatureJetRate v n i)
        (And (∀ n i, Equivalent (gridJet h v n i).j2 (gridJet h w n i).j2)
          (∀ n j, Equivalent ((u n j).sub (v n j)).abs (m.add (((ofNat n).mul k).mul τ))))) :=
  let rate := fun (w : Nat → Int → FiniteRatio) (n : Nat) (i : Int) =>
    curvatureJetRate n i (gridJet h w n i)
  have same (c : FiniteRatio) (n : Nat) (i : Int) :
      Equivalent (rate (fun n i => ((w n i).add c)) n i) (rate w n i) :=
    have shift := gridJet_shift h c w n i
    curvatureRate_congr shift.left shift.right
  have total (n : Nat) : Le zero (m.add (((ofNat n).mul k).mul τ)) :=
    add_nonneg hm (mul_nonneg (mul_nonneg (ofNat_nonneg n) hk) hτ)
  And.intro
    (fun n i =>
      let r := rate w n i
      let r' := rate (fun n i => ((w n i).add m)) n i
      (eqv_of_certificate (add_congr (scheme n i) (equivalent_symm (mul_congr (equivalent_refl k)
          (same m n i)))) (prove rationalRing rationalRingLaws (.cons (w n.succ i) (.cons m (.cons
          (w n i) (.cons k (.cons r (.cons r' (Variables.nil rationalRing))))))) (.add (.add e0 e1)
          (.add (.add e2 (.mul e3 e4)) (.mul e3 e5))) (.add (.add (.add e2 e1) (.mul e3 e5))
          (.add e0 (.mul e3 e4))) rfl)))
    (And.intro
      (fun n i =>
        let c := (((ofNat n).mul k).mul τ).neg
        let r := rate w n i
        let r' := rate (fun n i => ((w n i).add c)) n i
        abs_le_congr (eqv_of_certificate (add_congr (equivalent_symm (scheme n i)) (add_congr
            (mul_congr (equivalent_refl k) (same c n i)) (mul_congr (ofNat_succ n) (equivalent_refl
            (k.mul τ))))) (prove rationalRing rationalRingLaws (.cons k (.cons τ (.cons (w n.succ i)
            (.cons r (.cons (ofNat n) (.cons (ofNat n.succ) (.cons (w n i) (.cons r' (Variables.nil
            rationalRing))))))))) (.add (.neg (.mul e0 e1)) (.add e2 (.add (.mul e0 e3)
            (.mul (.add e4 .one) (.mul e0 e1))))) (.add (.sub (.add e2 (.neg (.mul (.mul e5 e0)
            e1))) (.add (.add e6 (.neg (.mul (.mul e4 e0) e1))) (.mul e0 e7))) (.add (.add e6
            (.mul e0 e3)) (.add (.mul e0 e7) (.mul e5 (.mul e0 e1))))) rfl))
          (abs_neg_le (le_of_equivalent (FiniteRatio.abs_of_nonneg (mul_nonneg hk hτ)))))
      (And.intro (fun n i => (gridJet_shift h (((ofNat n).mul k).mul τ).neg w n i).right)
        (fun n j => equivalent_trans (FiniteRatio.abs_congr
            (prove rationalRing rationalRingLaws (.cons (w n j) (.cons m (.cons (ofNat n) (.cons k
                (.cons τ (Variables.nil rationalRing)))))) (.sub (.add e0 e1) (.add e0
                (.neg (.mul (.mul e2 e3) e4)))) (.add e1 (.mul (.mul e2 e3) e4)) rfl))
          (FiniteRatio.abs_of_nonneg (total n)))))

/-! ### The parabola -/

/-- The parabola `G h² (i - i²)` with the second coefficient `-G` and the slope `G h` at zero. -/
def parabolaLevel (h G : FiniteRatio) (i : Int) : FiniteRatio :=
  ((G.mul (h.mul h)).mul ((FiniteRatio.ofInt i).sub ((FiniteRatio.ofInt i).mul (FiniteRatio.ofInt
      i))))

/-- The parabola raised by `E` for `i ≥ 0` and lowered by `E` for `i < 0`. -/
def raisedLevel (h G E : FiniteRatio) (i : Int) : FiniteRatio :=
  Int.casesOn (motive := fun _ => FiniteRatio) i (fun n => ((parabolaLevel h G (Int.ofNat n)).add
      E))
    (fun n => ((parabolaLevel h G (Int.negSucc n)).sub E))

/-- The distance of the two levels is `E` everywhere. -/
theorem raisedLevel_near (h G : FiniteRatio) (hE : Le zero E) (i : Int) :
    Equivalent ((raisedLevel h G E i).sub (parabolaLevel h G i)).abs E :=
  have size := FiniteRatio.abs_of_nonneg hE
  Int.casesOn (motive := fun i => Equivalent ((raisedLevel h G E i).sub (parabolaLevel h G i)).abs
      E) i
    (fun n =>
      let y := parabolaLevel h G (Int.ofNat n)
      equivalent_trans (FiniteRatio.abs_congr (prove rationalRing rationalRingLaws (.cons y (.cons E
          (Variables.nil rationalRing))) (.sub (.add e0 e1) e0) e1 rfl)) size)
    (fun n =>
      let y := parabolaLevel h G (Int.negSucc n)
      equivalent_trans (FiniteRatio.abs_congr (prove rationalRing rationalRingLaws (.cons y (.cons E
          (Variables.nil rationalRing))) (.sub (.sub e0 e1) e0) (.neg e1) rfl))
        (equivalent_trans (FiniteRatio.abs_neg E) size))

/-- The second coefficient of the jets of the parabola is `-G` everywhere. -/
theorem parabolaLevel_second (hh : Lt zero h) (G : FiniteRatio) (n : Nat) (i : Int) :
    Equivalent (gridJet h (fun _ => parabolaLevel h G) n i).j2 G.neg :=
  let g := halfInv h
  let x := FiniteRatio.ofInt i
  let y := FiniteRatio.ofInt (i.add Int.one)
  let z := FiniteRatio.ofInt (i.sub Int.one)
  let w := ((G.mul (h.mul h)).mul ((g.mul g).add (g.mul g)))
  have ey : Equivalent y (x.add one) := ofInt_succ i
  have ez : Equivalent z (x.sub one) := ofInt_pred i
  have unit : Equivalent ((h.add h).mul g) one := halfInv_unit hh
  (eqv_of_certificate (add_congr (mul_congr (equivalent_refl w) ey) (add_congr (equivalent_symm
      (mul_congr (equivalent_refl w) (mul_congr ey ey))) (add_congr (mul_congr (equivalent_refl w)
      ez) (add_congr (equivalent_symm (mul_congr (equivalent_refl w) (mul_congr ez ez)))
      (equivalent_symm (mul_congr (equivalent_refl G) (mul_congr unit unit))))))) (prove
      rationalRing rationalRingLaws (.cons G (.cons h (.cons y (.cons x (.cons z (.cons g
      (Variables.nil rationalRing))))))) (.add (.mul (.add (.sub (.mul (.mul e0 (.mul e1 e1))
      (.sub e2 (.mul e2 e2))) (.mul (.mul e0 (.mul e1 e1)) (.sub e3 (.mul e3 e3))))
      (.sub (.mul (.mul e0 (.mul e1 e1)) (.sub e4 (.mul e4 e4))) (.mul (.mul e0 (.mul e1 e1))
      (.sub e3 (.mul e3 e3))))) (.add (.mul e5 e5) (.mul e5 e5)))
      (.add (.mul (.mul (.mul e0 (.mul e1 e1)) (.add (.mul e5 e5) (.mul e5 e5))) (.add e3 .one))
      (.add (.mul (.mul (.mul e0 (.mul e1 e1)) (.add (.mul e5 e5) (.mul e5 e5))) (.mul e2 e2))
      (.add (.mul (.mul (.mul e0 (.mul e1 e1)) (.add (.mul e5 e5) (.mul e5 e5))) (.sub e3 .one))
      (.add (.mul (.mul (.mul e0 (.mul e1 e1)) (.add (.mul e5 e5) (.mul e5 e5))) (.mul e4 e4))
      (.mul e0 (.mul (.mul (.add e1 e1) e5) (.mul (.add e1 e1) e5)))))))) (.add (.neg e0)
      (.add (.mul (.mul (.mul e0 (.mul e1 e1)) (.add (.mul e5 e5) (.mul e5 e5))) e2)
      (.add (.mul (.mul (.mul e0 (.mul e1 e1)) (.add (.mul e5 e5) (.mul e5 e5))) (.mul (.add e3
      .one) (.add e3 .one))) (.add (.mul (.mul (.mul e0 (.mul e1 e1)) (.add (.mul e5 e5) (.mul e5
      e5))) e4) (.add (.mul (.mul (.mul e0 (.mul e1 e1)) (.add (.mul e5 e5) (.mul e5 e5)))
      (.mul (.sub e3 .one) (.sub e3 .one))) (.mul e0 (.mul .one .one))))))) rfl))

/-- The difference of the rates for the coefficients `G h + E / h`, `-(G + E / h²)` and `G h`, `-G`
is a positive multiple of `G E + (G h)² - 1`. Here `H` is the inverse of `h`. -/
theorem curvatureRate_gap {H : FiniteRatio} (unit : Equivalent (h.mul H) one)
    (G E : FiniteRatio) :
    let W := (one.add (((G.mul h).add (E.mul H)).mul ((G.mul h).add (E.mul H)))).inv
    let V := (one.add ((G.mul h).mul (G.mul h))).inv
    Equivalent ((curvatureRate ((G.mul h).add (E.mul H)) (G.add (E.mul (H.mul H))).neg).sub
        (curvatureRate (G.mul h) (G).neg))
      ((((W.add W).mul V).mul (E.mul (H.mul H))).mul (((G.mul E).add ((G.mul h).mul (G.mul h))).sub
          one)) :=
  let a := ((G.mul h).add (E.mul H))
  let b := (G.mul h)
  let W := (one.add (a.mul a)).inv
  let V := (one.add (b.mul b)).inv
  equivalent_trans (curvatureRate_sub a (G.add (E.mul (H.mul H))).neg b G.neg)
    (eqv_of_certificate (add_congr (mul_congr (equivalent_refl ((W.add W).mul (E.mul (H.mul H))))
        (inv_one_add_square b).left) (equivalent_symm (mul_congr (equivalent_refl
        ((((W.add W).mul E).mul (((G.mul G).mul V).add ((G.mul G).mul V))).mul (h.mul H))) unit)))
        (prove rationalRing rationalRingLaws (.cons W (.cons G (.cons E (.cons H (.cons h (.cons V
        (Variables.nil rationalRing))))))) (.add (.sub (.mul (.add e0 e0) (.sub (.neg (.add e1
        (.mul e2 (.mul e3 e3)))) (.neg e1))) (.mul (.mul (.mul (.add e0 e0) (.mul (.neg e1)
        (.add (.add (.mul e1 e4) (.mul e2 e3)) (.mul e1 e4)))) e5) (.sub (.add (.mul e1 e4) (.mul e2
        e3)) (.mul e1 e4)))) (.add (.mul (.mul (.add e0 e0) (.mul e2 (.mul e3 e3))) .one)
        (.mul (.mul (.mul (.mul (.add e0 e0) e2) (.add (.mul (.mul e1 e1) e5) (.mul (.mul e1 e1)
        e5))) (.mul e4 e3)) (.mul e4 e3)))) (.add (.mul (.mul (.mul (.add e0 e0) e5) (.mul e2
        (.mul e3 e3))) (.sub (.add (.mul e1 e2) (.mul (.mul e1 e4) (.mul e1 e4))) .one))
        (.add (.mul (.mul (.add e0 e0) (.mul e2 (.mul e3 e3))) (.mul (.add .one (.mul (.mul e1 e4)
        (.mul e1 e4))) e5)) (.mul (.mul (.mul (.mul (.add e0 e0) e2) (.add (.mul (.mul e1 e1) e5)
        (.mul (.mul e1 e1) e5))) (.mul e4 e3)) .one))) rfl))

/-- **Growth without the condition on the curvature.** Let `h`, `k`, `E` be positive and
`G E + (G h)² > 1`. The parabola `G h² (i - i²)` and the parabola raised by `E` on the right and
lowered by `E` on the left have the distance `E`. After one step of the jet scheme their distance at
zero is greater than `E`, for every `k > 0`. -/
theorem curvatureJet_expands (hh : Lt zero h) (hk : Lt zero k) (hE : Lt zero E)
    (large : Lt one ((G.mul E).add ((G.mul h).mul (G.mul h)))) :
    Lt E ((jetSolution h k curvatureJetRate (raisedLevel h G E) Nat.one Int.zero).sub (jetSolution h
        k curvatureJetRate (parabolaLevel h G) Nat.one Int.zero)) :=
  let H := h.inv
  let g := halfInv h
  let x := FiniteRatio.ofInt (Int.zero.sub Int.one)
  let y := FiniteRatio.ofInt Int.zero
  let z := FiniteRatio.ofInt (Int.zero.add Int.one)
  let a := gridJet h (fun _ => raisedLevel h G E) Nat.zero Int.zero
  let b := gridJet h (fun _ => parabolaLevel h G) Nat.zero Int.zero
  have ex : Equivalent (x.sub (x.mul x)) (one.add one).neg := Omega.rfl
  have ez : Equivalent (z.sub (z.mul z)) zero := Omega.rfl
  have unit : Equivalent (h.mul H) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hh)
  have unit₂ : Equivalent ((h.add h).mul g) one := halfInv_unit hh
  have double : Equivalent (g.add g) H := halfInv_double h
  let X := ((G.mul (h.mul h)).mul (x.sub (x.mul x)))
  let Y := ((G.mul (h.mul h)).mul (y.sub (y.mul y)))
  let Z' := ((G.mul (h.mul h)).mul (z.sub (z.mul z)))
  let m := (G.mul (h.mul h))
  have eX : Equivalent X ((G.mul (h.mul h)).mul (one.add one).neg) := mul_congr (equivalent_refl m)
      ex
  have eZ : Equivalent Z' ((G.mul (h.mul h)).mul zero) := mul_congr (equivalent_refl m) ez
  have times (c : FiniteRatio) {s t : FiniteRatio} (e : Equivalent s t) :
      Equivalent (c.mul s) (c.mul t) := mul_congr (equivalent_refl c) e
  have b₁ : Equivalent b.j1 (G.mul h) := eqv_of_certificate (add_congr (times g eZ) (add_congr
      (equivalent_symm (times g eX)) (times (G.mul h) unit₂))) (prove rationalRing rationalRingLaws
      (.cons Z' (.cons X (.cons g (.cons G (.cons h (Variables.nil rationalRing))))))
      (.add (.mul (.sub e0 e1) e2) (.add (.mul e2 (.mul (.mul e3 (.mul e4 e4)) .zero))
      (.add (.mul e2 e1) (.mul (.mul e3 e4) .one)))) (.add (.mul e3 e4) (.add (.mul e2 e0)
      (.add (.mul e2 (.mul (.mul e3 (.mul e4 e4)) (.neg (.add .one .one)))) (.mul (.mul e3 e4)
      (.mul (.add e4 e4) e2))))) rfl)
  have b₂ : Equivalent b.j2 G.neg := parabolaLevel_second hh G Nat.zero Int.zero
  have a₁ : Equivalent a.j1 ((G.mul h).add (E.mul H)) := eqv_of_certificate (add_congr b₁ (times E
      double)) (prove rationalRing rationalRingLaws (.cons Z' (.cons E (.cons X (.cons g (.cons G
      (.cons h (.cons H (Variables.nil rationalRing)))))))) (.add (.mul (.sub (.add e0 e1) (.sub e2
      e1)) e3) (.add (.mul e4 e5) (.mul e1 e6))) (.add (.add (.mul e4 e5) (.mul e1 e6))
      (.add (.mul (.sub e0 e2) e3) (.mul e1 (.add e3 e3)))) rfl)
  have a₂ : Equivalent a.j2 (G.add (E.mul (H.mul H))).neg :=
    eqv_of_certificate (add_congr b₂ (equivalent_symm (times E (mul_congr double double)))) (prove
        rationalRing rationalRingLaws (.cons Z' (.cons E (.cons Y (.cons X (.cons g (.cons G (.cons
        H (Variables.nil rationalRing)))))))) (.add (.mul (.add (.sub (.add e0 e1) (.add e2 e1))
        (.sub (.sub e3 e1) (.add e2 e1))) (.add (.mul e4 e4) (.mul e4 e4))) (.add (.neg e5) (.mul e1
        (.mul (.add e4 e4) (.add e4 e4))))) (.add (.neg (.add e5 (.mul e1 (.mul e6 e6))))
        (.add (.mul (.add (.sub e0 e2) (.sub e3 e2)) (.add (.mul e4 e4) (.mul e4 e4))) (.mul e1
        (.mul e6 e6)))) rfl)
  let W := (one.add (((G.mul h).add (E.mul H)).mul ((G.mul h).add (E.mul H)))).inv
  let V := (one.add ((G.mul h).mul (G.mul h))).inv
  let t := ((((W.add W).mul V).mul (E.mul (H.mul H))).mul (((G.mul E).add ((G.mul h).mul (G.mul
      h))).sub one))
  let α := curvatureRate a.j1 a.j2
  let β := curvatureRate b.j1 b.j2
  have gap : Equivalent (α.sub β) t :=
    equivalent_trans (rationalRingLaws.sub_congr (curvatureRate_congr a₁ a₂)
      (curvatureRate_congr b₁ b₂)) (curvatureRate_gap unit G E)
  have hH : Lt zero H := FiniteRatio.inv_pos_iff.mpr hh
  have hW : Lt zero W := FiniteRatio.inv_pos_iff.mpr (one_add_square_pos _)
  have hV : Lt zero V := FiniteRatio.inv_pos_iff.mpr (one_add_square_pos _)
  have positive : Lt zero (k.mul t) := FiniteRatio.mul_pos hk (FiniteRatio.mul_pos
    (FiniteRatio.mul_pos (FiniteRatio.mul_pos (FiniteRatio.add_lt_add_of_lt_of_le hW hW.left) hV)
      (FiniteRatio.mul_pos hE (FiniteRatio.mul_pos hH hH))) (FiniteRatio.sub_pos_iff.mpr large))
  FiniteRatio.lt_congr (equivalent_refl E)
    (eqv_of_certificate (equivalent_symm (times k gap)) (prove rationalRing rationalRingLaws (.cons
        E (.cons k (.cons t (.cons α (.cons β (.cons Y (Variables.nil rationalRing)))))))
        (.add (.add e0 (.mul e1 e2)) (.mul e1 (.sub e3 e4))) (.add (.sub (.add (.add e5 e0) (.mul e1
        e3)) (.add e5 (.mul e1 e4))) (.mul e1 e2)) rfl))
    (FiniteRatio.lt_add_of_pos positive E)

/-- **A numerical example.** For `h = 1`, `k = 1 / 2`, `G = 1` and `E = 1` the distance of the two
solutions grows in one step from `1` to `11 / 10`, although `2 k = h²`. -/
theorem curvatureJet_expands_example :
    Equivalent (FiniteRatio.sub
        (jetSolution one oneHalf curvatureJetRate (raisedLevel one one one) Nat.one Int.zero)
        (jetSolution one oneHalf curvatureJetRate (parabolaLevel one one) Nat.one Int.zero))
      (FiniteRatio.natDiv (Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ)
        (Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ)) := Omega.rfl

/-! ### The exact condition for one step -/

/-- **The exact condition for one step.** Let `h`, `k`, `E` be positive and `G ≥ 0`. The following
are equivalent. First, whenever two solutions of the jet scheme differ by at most `E` at time zero
and the second coefficients of the jets of one of them are at most `G`, they differ by at most `E`
after one step. Second, `2 k ≤ h²` and `G E + (G h)² ≤ 1`. -/
theorem curvatureJet_step_iff (hh : Lt zero h) (hk : Lt zero k) (hE : Lt zero E) (hG : Le zero G) :
    Iff (∀ u v : Nat → Int → FiniteRatio, (∀ n i, JetStep h k curvatureJetRate u n i) →
        (∀ n i, JetStep h k curvatureJetRate v n i) →
        (∀ i, Le ((gridJet h v Nat.zero i).j2).abs G) →
        (∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs E) →
        ∀ j, Le ((u Nat.one j).sub (v Nat.one j)).abs E)
      (And (Le ((one.add one).mul k) (h.mul h))
        (Le ((G.mul E).add ((G.mul h).mul (G.mul h))) one)) :=
  Iff.intro
    (fun stable => And.intro
      ((FiniteRatio.lt_or_le (h.mul h) ((one.add one).mul k)).elim
        (fun large =>
          have grow := curvatureJet_unstable hh large hE.left
          let g := halfInv h
          have rest (x : FiniteRatio) : Equivalent (x.sub zero).abs x.abs :=
            FiniteRatio.abs_congr (prove rationalRing rationalRingLaws (.cons x (Variables.nil
                rationalRing)) (.sub e0 .zero) e0 rfl)
          have small : Le (jetSawtooth h k E Nat.one Int.zero).abs E :=
            le_trans (ge_of_equivalent (rest _)) (stable (jetSawtooth h k E) (fun _ _ => zero)
                (jetSawtooth_step h k E) (curvatureJet_zero h k)
              (fun _ => abs_le_congr (x := zero) (prove rationalRing rationalRingLaws (.cons g
                  (Variables.nil rationalRing)) .zero (.mul (.add (.sub .zero .zero) (.sub .zero
                  .zero)) (.add (.mul e0 e0) (.mul e0 e0))) rfl)
                (le_trans (le_of_equivalent (FiniteRatio.abs_of_nonneg (le_refl zero))) hG))
              (fun j => le_of_equivalent (equivalent_trans (rest _) (grow.right.left j))) Int.zero)
          have large : Lt E (jetSawtooth h k E Nat.one Int.zero).abs :=
            let q := (((((one.add one).add one).add one).mul ((one.mul k).mul (h.inv.mul
                h.inv))).sub one)
            FiniteRatio.lt_congr (prove rationalRing rationalRingLaws (.cons E (Variables.nil
                rationalRing)) (.mul e0 .one) e0 rfl) (equivalent_symm (equivalent_trans
                (grow.right.right Nat.zero Int.zero) (equivalent_trans
                  (mul_congr (equivalent_refl _) (grow.right.left Int.zero)) (prove rationalRing
                      rationalRingLaws (.cons q (.cons E (Variables.nil rationalRing))) (.mul e0 e1)
                      (.mul e1 e0) rfl))))
              (FiniteRatio.mul_lt_mul_of_pos_left hE grow.left)
          (FiniteRatio.lt_iff_not_le.mp large small).elim)
        (fun le => le))
      ((FiniteRatio.lt_or_le one ((G.mul E).add ((G.mul h).mul (G.mul h)))).elim
        (fun large =>
          have small := le_of_abs_le (stable (jetSolution h k curvatureJetRate (raisedLevel h G E))
            (jetSolution h k curvatureJetRate (parabolaLevel h G)) (jetSolution_step _ _ _ _)
            (jetSolution_step _ _ _ _)
            (fun i => le_trans (le_of_equivalent (equivalent_trans
                (FiniteRatio.abs_congr (parabolaLevel_second hh G Nat.zero i))
                (equivalent_trans (FiniteRatio.abs_neg G) (FiniteRatio.abs_of_nonneg hG))))
              (le_refl G))
            (fun i => le_of_equivalent (raisedLevel_near h G hE.left i)) Int.zero)
          (FiniteRatio.lt_iff_not_le.mp (curvatureJet_expands hh hk hE large) small).elim)
        (fun le => le)))
    (fun c _ v hu hv second start j =>
      have inside {l : Nat} (hl : Le ((ofNat l.succ).mul k) k) : Eq l Nat.zero :=
        Nat.casesOn (motive := fun l => Le ((ofNat l.succ).mul k) k → Eq l Nat.zero) l
          (fun _ => Eq.refl _)
          (fun l hl => (FiniteRatio.lt_iff_not_le.mp hk
            (le_of_certificate (add_le_add hl (add_le_add (ge_of_equivalent (mul_congr (ofNat_succ
                l.succ) (equivalent_refl k))) (mul_le_mul_of_nonneg_right hk.left (ofNat_le
                (Nat.succ_le_succ (Nat.zero_le l)))))) (prove rationalRing rationalRingLaws (.cons k
                (.cons (ofNat l.succ.succ) (.cons (ofNat l.succ) (Variables.nil rationalRing))))
                (.add e0 (.add e0 (.add (.mul e1 e0) (.mul e2 e0)))) (.add .zero (.add (.mul e1 e0)
                (.add (.mul (.add e2 .one) e0) (.mul .one e0)))) rfl))).elim) hl
      le_trans (curvatureJet_error (T := k) (τ := zero) (G := G) (m := E) hh hk.left c.left
          (le_refl zero) (le_trans (le_of_equivalent
            (prove rationalRing rationalRingLaws (.cons G (.cons E (.cons k (.cons h (Variables.nil
                rationalRing))))) (.add (.mul e0 (.add e1 (.mul e2 .zero))) (.mul (.mul e0 e3)
                (.mul e0 e3))) (.add (.mul e0 e1) (.mul (.mul e0 e3) (.mul e0 e3))) rfl)) c.right)
          (fun l _ => hu l)
          (fun l _ i =>
            let w := curvatureJetRate l i (gridJet h v l i)
            abs_le_congr (x := zero) (eqv_of_certificate (equivalent_symm (hv l i)) (prove
                rationalRing rationalRingLaws (.cons (v l.succ i) (.cons (v l i) (.cons k (.cons w
                (Variables.nil rationalRing))))) (.add .zero e0) (.add (.sub e0 (.add e1 (.mul e2
                e3))) (.add e1 (.mul e2 e3))) rfl))
              (le_trans (le_of_equivalent (FiniteRatio.abs_of_nonneg (le_refl zero)))
                (le_of_equivalent (prove rationalRing rationalRingLaws (.cons k (Variables.nil
                    rationalRing)) .zero (.mul e0 .zero) rfl))))
          (fun _ hl i => Eq.subst (motive := fun l => Le ((gridJet h v l i).j2).abs G)
            (inside hl).symm (second i))
          start Nat.one (le_of_equivalent (prove rationalRing rationalRingLaws (.cons k
              (Variables.nil rationalRing)) (.mul .one e0) e0 rfl)) j)
        (le_of_equivalent (prove rationalRing rationalRingLaws (.cons E (.cons k (Variables.nil
            rationalRing))) (.add e0 (.mul (.mul .one e1) .zero)) e0 rfl)))

/-- **No pair of steps makes the jet scheme a contraction.** For all positive `h`, `k`, `E` there
are two solutions with a distance of at most `E` at time zero and a greater distance after one step.
For the scheme in divergence form this happens only for `2 k > h²`. -/
theorem curvatureJet_not_contraction (hh : Lt zero h) (hk : Lt zero k) (hE : Lt zero E) :
    Exists fun u : Nat → Int → FiniteRatio => Exists fun v : Nat → Int → FiniteRatio =>
      And (∀ n i, JetStep h k curvatureJetRate u n i)
        (And (∀ n i, JetStep h k curvatureJetRate v n i)
          (And (∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs E)
            (Lt E ((u Nat.one (Int.zero)).sub (v Nat.one (Int.zero))).abs))) :=
  let D := E.inv
  let G := (D.add D)
  have unit : Equivalent (E.mul D) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hE)
  have large : Lt one ((G.mul E).add ((G.mul h).mul (G.mul h))) :=
    FiniteRatio.lt_of_lt_of_le (FiniteRatio.lt_add_of_pos FiniteRatio.zero_lt_one one)
      (le_of_certificate (add_le_add (ge_of_equivalent unit) (add_le_add (ge_of_equivalent unit)
          (square_nonneg (G.mul h)))) (prove rationalRing rationalRingLaws (.cons E (.cons D (.cons
          G (.cons h (Variables.nil rationalRing))))) (.add (.add .one .one) (.add (.mul e0 e1)
          (.add (.mul e0 e1) (.mul (.mul e2 e3) (.mul e2 e3))))) (.add (.add (.mul (.add e1 e1) e0)
          (.mul (.mul e2 e3) (.mul e2 e3))) (.add .one (.add .one .zero))) rfl))
  Exists.intro (jetSolution h k curvatureJetRate (raisedLevel h G E))
    (Exists.intro (jetSolution h k curvatureJetRate (parabolaLevel h G))
      (And.intro (jetSolution_step _ _ _ _) (And.intro (jetSolution_step _ _ _ _) (And.intro
        (fun i => le_of_equivalent (raisedLevel_near h G hE.left i))
        (FiniteRatio.lt_of_lt_of_le (curvatureJet_expands hh hk hE large)
          (FiniteRatio.le_abs_self _))))))

end Omega.GridScheme
