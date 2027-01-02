/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Jet.Curvature
public import OmegaMath.Calculus.GridScheme.Jet.Taylor

/-!
Omega original.

Second order for the jet scheme of the curvature flow. If the values of a solution have Taylor
bounds in time and in place, they satisfy the scheme up to `k C h²` with
`C = P / 2 + K + 2 Q + 2 F (N + Q)`. The error is at most the initial error plus `T C h²`. The
constant is at most the constant of the scheme in divergence form, and no term for the computation
of an arctangent appears. In exchange the step `h` has to be small compared with the second
derivative of the solution.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

variable {h k T P Q K F N m : FiniteRatio} {u v p : Nat → Int → FiniteRatio}
  {q : Nat → Int → Nat → FiniteRatio}

/-- The number `|x + y|` is at most `(1 + x²) (1 + y²)`. -/
theorem abs_add_le_product (x y : FiniteRatio) :
    Le (x.add y).abs ((one.add (x.mul x)).mul (one.add (y.mul y))) :=
  let o := oneHalf
  have rest : Le zero ((x.mul y).mul (x.mul y)) := square_nonneg _
  have quarter : Le zero (o.mul one) := mul_nonneg oneHalf_pos.left FiniteRatio.zero_le_one
  have o₁ (c : FiniteRatio) : Le (c.mul (o.add o)) (c.mul one) :=
    le_of_equivalent (mul_congr (equivalent_refl c) oneHalf_add)
  have o₂ (c : FiniteRatio) : Le (c.mul one) (c.mul (o.add o)) :=
    ge_of_equivalent (mul_congr (equivalent_refl c) oneHalf_add)
  abs_le
    (le_of_certificate (add_le_add (square_nonneg (x.sub o)) (add_le_add (square_nonneg (y.sub o))
        (add_le_add rest (add_le_add quarter (add_le_add (o₂ x) (add_le_add (o₂ y) (add_le_add
        (o₁ o) (o₁ one)))))))) (prove rationalRing rationalRingLaws (.cons x (.cons y (.cons o
        (Variables.nil rationalRing)))) (.add (.add e0 e1) (.add (.mul (.sub e0 e2) (.sub e0 e2))
        (.add (.mul (.sub e1 e2) (.sub e1 e2)) (.add (.mul (.mul e0 e1) (.mul e0 e1)) (.add (.mul e2
        .one) (.add (.mul e0 (.add e2 e2)) (.add (.mul e1 (.add e2 e2)) (.add (.mul e2 .one)
        (.mul .one .one))))))))) (.add (.mul (.add .one (.mul e0 e0)) (.add .one (.mul e1 e1)))
        (.add .zero (.add .zero (.add .zero (.add .zero (.add (.mul e0 .one) (.add (.mul e1 .one)
        (.add (.mul e2 (.add e2 e2)) (.mul .one (.add e2 e2)))))))))) rfl))
    (le_of_certificate (add_le_add (square_nonneg (x.add o)) (add_le_add (square_nonneg (y.add o))
        (add_le_add rest (add_le_add quarter (add_le_add (o₁ x) (add_le_add (o₁ y) (add_le_add
        (o₁ o) (o₁ one)))))))) (prove rationalRing rationalRingLaws (.cons x (.cons y (.cons o
        (Variables.nil rationalRing)))) (.add (.neg (.add e0 e1)) (.add (.mul (.add e0 e2) (.add e0
        e2)) (.add (.mul (.add e1 e2) (.add e1 e2)) (.add (.mul (.mul e0 e1) (.mul e0 e1))
        (.add (.mul e2 .one) (.add (.mul e0 .one) (.add (.mul e1 .one) (.add (.mul e2 .one)
        (.mul .one .one))))))))) (.add (.mul (.add .one (.mul e0 e0)) (.add .one (.mul e1 e1)))
        (.add .zero (.add .zero (.add .zero (.add .zero (.add (.mul e0 (.add e2 e2)) (.add (.mul e1
        (.add e2 e2)) (.add (.mul e2 (.add e2 e2)) (.mul .one (.add e2 e2)))))))))) rfl))

/-- **The rate of the curvature flow is Lipschitz.** The rates for the coefficients `a`, `c` and
`b`, `d` differ by at most `2 |c - d| + 2 |d| |a - b|`. -/
theorem curvatureRate_lipschitz (a c b d : FiniteRatio) :
    Le ((curvatureRate a c).sub (curvatureRate b d)).abs
      (((c.sub d).abs.mul (one.add one)).add ((d.abs.mul (a.sub b).abs).mul (one.add one))) :=
  let W := (one.add (a.mul a)).inv
  let V := (one.add (b.mul b)).inv
  have eW := inv_one_add_square a
  have eV := inv_one_add_square b
  have hν : Le zero (W.add W) := add_nonneg eW.right.left eW.right.left
  have hw : Le zero ((W.add W).mul V) := mul_nonneg hν eV.right.left
  have first : Le (W.add W).abs (one.add one) := le_trans (le_of_equivalent
      (FiniteRatio.abs_of_nonneg hν))
    (le_of_certificate (add_le_add eW.right.right eW.right.right) (prove rationalRing
        rationalRingLaws (.cons W (Variables.nil rationalRing)) (.add (.add e0 e0) (.add .one .one))
        (.add (.add .one .one) (.add e0 e0)) rfl))
  have second : Le (((W.add W).mul V).mul (a.add b)).abs (one.add one) :=
    le_trans (abs_mul_le hw (abs_add_le_product a b)) (le_of_equivalent
      (eqv_of_certificate (mul_congr (add_congr eW.left eW.left) eV.left) (prove rationalRing
          rationalRingLaws (.cons W (.cons V (.cons a (.cons b (Variables.nil rationalRing)))))
          (.add (.mul (.mul (.add e0 e0) e1) (.mul (.add .one (.mul e2 e2)) (.add .one (.mul e3
          e3)))) (.mul (.add .one .one) .one)) (.add (.add .one .one) (.mul (.add (.mul (.add .one
          (.mul e2 e2)) e0) (.mul (.add .one (.mul e2 e2)) e0)) (.mul (.add .one (.mul e3 e3)) e1)))
          rfl)))
  abs_le_congr (equivalent_symm (curvatureRate_sub a c b d))
    (abs_sub_le
      (abs_le_congr (FiniteRatio.mul_comm (c.sub d) (W.add W))
        (abs_mul_le_mul (le_refl (c.sub d).abs) first))
      (abs_le_congr (prove rationalRing rationalRingLaws (.cons d (.cons a (.cons b (.cons W (.cons
          V (Variables.nil rationalRing)))))) (.mul (.mul e0 (.sub e1 e2)) (.mul (.mul (.add e3 e3)
          e4) (.add e1 e2))) (.mul (.mul (.mul (.add e3 e3) (.mul e0 (.add e1 e2))) e4) (.sub e1
          e2)) rfl)
        (abs_mul_le_mul (le_of_equivalent (FiniteRatio.abs_mul d (a.sub b))) second)))

/-! ### The residual -/

/-- The constant `C = P / 2 + K + 2 Q + 2 F (N + Q)` of the jet scheme. -/
def curvatureJetConstant (P Q K F N : FiniteRatio) : FiniteRatio :=
  ((((P.mul oneHalf).add K).add (Q.add Q)).add ((F.add F).mul (N.add Q)))

/-- The constant is nonnegative. -/
theorem curvatureJetConstant_nonneg (hP : Le zero P) (hQ : Le zero Q) (hK : Le zero K)
    (hF : Le zero F) (hN : Le zero N) : Le zero (curvatureJetConstant P Q K F N) :=
  add_nonneg (add_nonneg (add_nonneg (mul_nonneg hP oneHalf_pos.left) hK) (add_nonneg hQ hQ))
    (mul_nonneg (add_nonneg hF hF) (add_nonneg hN hQ))

/-- **The constant of the jet scheme is at most that of the scheme in divergence form.** The theorem
on the error of the jet scheme has the additional condition `G (m + T C h²) + (G h)² ≤ 1`. -/
theorem curvatureJetConstant_le (hQ : Le zero Q) (hF : Le zero F) (hN : Le zero N) :
    Le (curvatureJetConstant P Q K F N) (curvatureConstant P Q K F N) :=
  let S := (N.add Q)
  let G := (F.add Q)
  let t := oneThird
  have hS : Le zero S := add_nonneg hN hQ
  have hG : Le zero ((((one.add one).add one).add one).mul G) := mul_nonneg (ofNat_nonneg
      Nat.one.succ.succ.succ) (add_nonneg hF hQ)
  have hFS : Le zero (F.mul S) := mul_nonneg hF hS
  have squares : Le zero (F.mul ((S.mul S).add (G.mul G))) :=
    mul_nonneg hF (add_nonneg (square_nonneg S) (square_nonneg G))
  have cube : Le zero (((((((one.add one).add one).add one).mul G).mul ((((one.add one).add one).add
      one).mul G)).mul ((((one.add one).add one).add one).mul G)).mul t) :=
    mul_nonneg (mul_nonneg (mul_nonneg hG hG) hG) oneThird_nonneg
  (le_of_certificate (add_le_add hQ (add_le_add hQ (add_le_add hFS (add_le_add hFS (add_le_add
      squares (add_le_add squares (add_le_add squares (add_le_add squares cube)))))))) (prove
      rationalRing rationalRingLaws (.cons P (.cons oneHalf (.cons K (.cons Q (.cons F (.cons S
      (.cons G (.cons t (Variables.nil rationalRing))))))))) (.add (.add (.add (.add (.mul e0 e1)
      e2) (.add e3 e3)) (.mul (.add e4 e4) e5)) (.add e3 (.add e3 (.add (.mul e4 e5) (.add (.mul e4
      e5) (.add (.mul e4 (.add (.mul e5 e5) (.mul e6 e6))) (.add (.mul e4 (.add (.mul e5 e5)
      (.mul e6 e6))) (.add (.mul e4 (.add (.mul e5 e5) (.mul e6 e6))) (.add (.mul e4 (.add (.mul e5
      e5) (.mul e6 e6))) (.mul (.mul (.mul (.mul (.add (.add (.add .one .one) .one) .one) e6)
      (.mul (.add (.add (.add .one .one) .one) .one) e6)) (.mul (.add (.add (.add .one .one) .one)
      .one) e6)) e7)))))))))) (.add (.add (.add (.mul e0 e1) e2) (.add (.add (.add (.add e3 e3)
      (.mul (.add e4 e4) (.add (.add e5 (.mul e5 e5)) (.mul e6 e6)))) (.add (.add e3 e3)
      (.mul (.add e4 e4) (.add (.add e5 (.mul e5 e5)) (.mul e6 e6)))))
      (.mul (.mul (.mul (.mul (.add (.add (.add .one .one) .one) .one) e6)
      (.mul (.add (.add (.add .one .one) .one) .one) e6)) (.mul (.add (.add (.add .one .one) .one)
      .one) e6)) e7))) (.add .zero (.add .zero (.add .zero (.add .zero (.add .zero (.add .zero
      (.add .zero (.add .zero .zero))))))))) rfl))

/-- The second coefficient of the grid jet of samples is at most `F + Q`. -/
theorem CurvatureSamples.jet_second (d : CurvatureSamples h k T P Q K F N v p q) (hh : Lt zero h)
    (h₁ : Le h one) (hQ : Le zero Q) {n : Nat} (hn : Le ((ofNat n.succ).mul k) T) (j : Int) :
    Le ((gridJet h v n j).j2).abs (F.add Q) :=
  let b := (gridJet h v n j).j2
  let c := q n j Nat.one.succ
  have near : Le (b.sub c).abs (Q.mul (h.mul h)) :=
    (TaylorPair.threeJet_near hh (d.place n hn j)).right
  have small : Le (h.mul h) one := le_trans (FiniteRatio.mul_le_mul h₁ h₁ hh.left
    FiniteRatio.zero_le_one) (le_of_equivalent (prove rationalRing rationalRingLaws (Variables.nil
        rationalRing) (.mul .one .one) .one rfl))
  abs_le_congr (prove rationalRing rationalRingLaws (.cons c (.cons b (Variables.nil rationalRing)))
      (.add e0 (.sub e1 e0)) e1 rfl) (abs_add_le (d.second n hn j) (le_trans near
    (le_trans (mul_le_mul_of_nonneg_left hQ small) (le_of_equivalent (prove rationalRing
        rationalRingLaws (.cons Q (Variables.nil rationalRing)) (.mul e0 .one) e0 rfl)))))

/-- **The residual of the jet scheme.** For `0 < h ≤ 1` and `0 ≤ 2 k ≤ h²` the samples of a solution
of the curvature flow satisfy the jet scheme up to `k C h²` with
`C = curvatureJetConstant P Q K F N`. -/
theorem CurvatureSamples.jet_residual (d : CurvatureSamples h k T P Q K F N v p q) (hh : Lt zero h)
    (h₁ : Le h one) (hk : Le zero k) (steps : Le ((one.add one).mul k) (h.mul h)) (hP : Le zero P)
    (hQ : Le zero Q) {n : Nat} (hn : Le ((ofNat n.succ).mul k) T) (j : Int) :
    JetResidual h k ((curvatureJetConstant P Q K F N).mul (h.mul h)) curvatureJetRate v n j :=
  let b := gridJet h v n j
  let x := q n j Nat.one
  let c := q n j Nat.one.succ
  let w := curvatureRate x c
  let w' := curvatureRate b.j1 b.j2
  let s := (h.mul h)
  have near := TaylorPair.threeJet_near hh (d.place n hn j)
  have hs : Le zero s := square_nonneg h
  have hF : Le zero F := nonneg_of_abs_le (d.second n hn j)
  have weight : Le zero ((P.mul k).mul oneHalf) := mul_nonneg (mul_nonneg hP hk) oneHalf_pos.left
  have slope : Le (b.j1.sub x).abs ((N.add Q).mul s) := le_trans near.left
    (le_of_certificate (add_le_add (mul_le_mul_of_nonneg_right hs (d.third n hn j))
        (mul_le_mul_of_nonneg_left (mul_nonneg hQ hs) h₁)) (prove rationalRing rationalRingLaws
        (.cons (q n j Nat.one.succ.succ).abs (.cons h (.cons Q (.cons N (Variables.nil
        rationalRing))))) (.add (.add (.mul e0 (.mul e1 e1)) (.mul e2 (.mul (.mul e1 e1) e1)))
        (.add (.mul e3 (.mul e1 e1)) (.mul (.mul e2 (.mul e1 e1)) .one))) (.add (.mul (.add e3 e2)
        (.mul e1 e1)) (.add (.mul e0 (.mul e1 e1)) (.mul (.mul e2 (.mul e1 e1)) e1))) rfl))
  have product : Le (c.abs.mul (b.j1.sub x).abs) (F.mul ((N.add Q).mul s)) :=
    FiniteRatio.mul_le_mul (d.second n hn j) slope (FiniteRatio.abs_nonneg _) hF
  have rates : Le (w'.sub w).abs (((Q.mul s).mul (one.add one)).add ((F.mul ((N.add Q).mul s)).mul
      (one.add one))) :=
    le_trans (curvatureRate_lipschitz b.j1 b.j2 x c)
      (add_le_add (mul_le_mul_of_nonneg_right (ofNat_nonneg Nat.one.succ) near.right)
        (mul_le_mul_of_nonneg_right (ofNat_nonneg Nat.one.succ) product))
  abs_le_congr
    (prove rationalRing rationalRingLaws (.cons (v n.succ j) (.cons (v n j) (.cons (p n j) (.cons k
        (.cons w (.cons w' (Variables.nil rationalRing))))))) (.sub (.add (.sub e0 (.add e1 (.mul e2
        e3))) (.mul e3 (.sub e2 e4))) (.mul e3 (.sub e5 e4))) (.sub e0 (.add e1 (.mul e3 e5))) rfl)
    (le_trans (abs_sub_le (abs_add_le (d.later n hn j)
          (abs_mul_le hk (curvatureRate_near (d.equation n hn j)))) (abs_mul_le hk rates))
      (le_of_certificate (add_le_add (ge_of_equivalent (mul_congr (equivalent_refl ((P.mul k).mul
          k)) oneHalf_add)) (mul_le_mul_of_nonneg_left weight steps)) (prove rationalRing
          rationalRingLaws (.cons P (.cons k (.cons K (.cons h (.cons Q (.cons F (.cons N (.cons
          oneHalf (Variables.nil rationalRing))))))))) (.add (.add (.add (.mul e0 (.mul e1 e1))
          (.mul e1 (.mul e2 (.mul e3 e3)))) (.mul e1 (.add (.mul (.mul e4 (.mul e3 e3)) (.add .one
          .one)) (.mul (.mul e5 (.mul (.add e6 e4) (.mul e3 e3))) (.add .one .one)))))
          (.add (.mul (.mul (.mul e0 e1) e1) (.add e7 e7)) (.mul (.mul (.mul e0 e1) e7) (.mul e3
          e3)))) (.add (.mul e1 (.mul (.add (.add (.add (.mul e0 e7) e2) (.add e4 e4))
          (.mul (.add e5 e5) (.add e6 e4))) (.mul e3 e3))) (.add (.mul (.mul (.mul e0 e1) e1) .one)
          (.mul (.mul (.mul e0 e1) e7) (.mul (.add .one .one) e1)))) rfl)))

/-! ### The error -/

/-- **Second order of the jet scheme of the curvature flow.** Let `0 < h ≤ 1` and `0 ≤ 2 k ≤ h²`.
Let `v` be samples of a solution with the constants `P`, `Q`, `K`, `F`, `N`, and let `u` solve the
jet scheme with an initial error of at most `m`. Let `G = F + Q` and
`C = P / 2 + K + 2 Q + 2 F (N + Q)`. If `G (m + T C h²) + (G h)² ≤ 1`, the error is at most
`m + T C h²` at every grid point with `n k ≤ T`. -/
theorem curvatureJet_convergence (d : CurvatureSamples h k T P Q K F N v p q) (hh : Lt zero h)
    (h₁ : Le h one) (hk : Le zero k) (steps : Le ((one.add one).mul k) (h.mul h)) (hP : Le zero P)
    (hQ : Le zero Q) (hK : Le zero K) (hF : Le zero F) (hN : Le zero N)
    (room : Le (((F.add Q).mul (m.add (T.mul ((curvatureJetConstant P Q K F N).mul (h.mul h))))).add
        (((F.add Q).mul h).mul ((F.add Q).mul h))) one)
    (scheme : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i, JetStep h k curvatureJetRate u l i)
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs m) (n : Nat)
    (hn : Le ((ofNat n).mul k) T) (j : Int) :
    Le ((u n j).sub (v n j)).abs (m.add (T.mul ((curvatureJetConstant P Q K F N).mul (h.mul h)))) :=
  curvatureJet_error_until (G := (F.add Q)) hh hk steps
    (mul_nonneg (curvatureJetConstant_nonneg hP hQ hK hF hN) (square_nonneg h)) room scheme
    (fun _ hl i => d.jet_residual hh h₁ hk steps hP hQ hl i)
    (fun _ hl i => d.jet_second hh h₁ hQ hl i) start n hn j

/-- **The error is at most `T C h²` for all small steps.** Let the initial values be exact, let
`0 ≤ 2 k ≤ h²`, and let `0 < h ≤ 1 / (1 + G (G + T C))` with `G = F + Q` and
`C = P / 2 + K + 2 Q + 2 F (N + Q)`. The threshold does not depend on the steps. Then the error of
the jet scheme is at most `T C h²` at every grid point with `n k ≤ T`. -/
theorem curvatureJet_second_order (d : CurvatureSamples h k T P Q K F N v p q) (hh : Lt zero h)
    (hk : Le zero k) (steps : Le ((one.add one).mul k) (h.mul h)) (hP : Le zero P) (hQ : Le zero Q)
    (hK : Le zero K) (hF : Le zero F) (hN : Le zero N)
    (small : Le (h.mul (one.add ((F.add Q).mul ((F.add Q).add (T.mul (curvatureJetConstant P Q K F
        N)))))) one)
    (scheme : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i, JetStep h k curvatureJetRate u l i)
    (start : ∀ i, Equivalent (u Nat.zero i) (v Nat.zero i)) (n : Nat) (hn : Le ((ofNat n).mul k) T)
    (j : Int) :
    Le ((u n j).sub (v n j)).abs (T.mul ((curvatureJetConstant P Q K F N).mul (h.mul h))) :=
  let C := curvatureJetConstant P Q K F N
  let G := (F.add Q)
  let X := (G.mul (G.add (T.mul C)))
  have hT : Le zero T := le_trans (mul_nonneg (ofNat_nonneg n) hk) hn
  have hG : Le zero G := add_nonneg hF hQ
  have hX : Le zero X := mul_nonneg hG (add_nonneg hG (mul_nonneg hT
    (curvatureJetConstant_nonneg hP hQ hK hF hN)))
  have hhX : Le zero (h.mul X) := mul_nonneg hh.left hX
  have h₁ : Le h one := le_of_certificate (add_le_add small hhX) (prove rationalRing
      rationalRingLaws (.cons h (.cons X (Variables.nil rationalRing))) (.add e0 (.add .one (.mul e0
      e1))) (.add .one (.add (.mul e0 (.add .one e1)) .zero)) rfl)
  have room : Le ((G.mul (zero.add (T.mul (C.mul (h.mul h))))).add ((G.mul h).mul (G.mul h))) one :=
    le_of_certificate (add_le_add small (add_le_add hh.left (mul_le_mul_of_nonneg_left hhX h₁)))
        (prove rationalRing rationalRingLaws (.cons G (.cons T (.cons C (.cons h (Variables.nil
        rationalRing))))) (.add (.add (.mul e0 (.add .zero (.mul e1 (.mul e2 (.mul e3 e3)))))
        (.mul (.mul e0 e3) (.mul e0 e3))) (.add .one (.add e3 (.mul (.mul e3 (.mul e0 (.add e0
        (.mul e1 e2)))) .one)))) (.add .one (.add (.mul e3 (.add .one (.mul e0 (.add e0 (.mul e1
        e2))))) (.add .zero (.mul (.mul e3 (.mul e0 (.add e0 (.mul e1 e2)))) e3)))) rfl)
  le_trans (curvatureJet_convergence (m := zero) d hh h₁ hk steps hP hQ hK hF hN room scheme
      (fun i =>
        let y := v Nat.zero i
        abs_le_congr (x := zero) (eqv_of_certificate (equivalent_symm (start i)) (prove rationalRing
            rationalRingLaws (.cons (u Nat.zero i) (.cons y (Variables.nil rationalRing)))
            (.add .zero e0) (.add (.sub e0 e1) e1) rfl)) (le_of_equivalent
            (FiniteRatio.abs_of_nonneg (le_refl zero))))
      n hn j)
    (le_of_equivalent (prove rationalRing rationalRingLaws (.cons T (.cons C (.cons h (Variables.nil
        rationalRing)))) (.add .zero (.mul e0 (.mul e1 (.mul e2 e2)))) (.mul e0 (.mul e1 (.mul e2
        e2))) rfl))

/-! ### Examples of samples -/

/-- **Every solution of the jet scheme is a family of samples.** If `v` solves the jet scheme up to
the time `T` and the second coefficients of its jets are at most `F`, the grid jets of `v` are the
coefficients of samples with `P = Q = K = N = 0`. So for every initial level there are samples. -/
theorem curvatureSamples_of_jetStep (hh : Lt zero h)
    (scheme : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i, JetStep h k curvatureJetRate v l i)
    (second : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i, Le ((gridJet h v l i).j2).abs F) :
    CurvatureSamples h k T zero zero zero F zero v
      (fun n i => curvatureJetRate n i (gridJet h v n i))
      (fun n i m => Nat.casesOn (motive := fun _ => FiniteRatio) m (v n i) (fun m =>
        Nat.casesOn (motive := fun _ => FiniteRatio) m (gridJet h v n i).j1 (fun m =>
          Nat.casesOn (motive := fun _ => FiniteRatio) m (gridJet h v n i).j2
            (fun _ => zero)))) :=
  have none {x y : FiniteRatio} (e : Equivalent zero x) (g : Equivalent zero y) : Le (x).abs y :=
    abs_le_congr e (le_trans (le_of_equivalent (FiniteRatio.abs_of_nonneg (le_refl zero)))
      (le_of_equivalent g))
  have fourth : Equivalent zero (zero.mul (((h.mul h).mul h).mul h)) := prove rationalRing
      rationalRingLaws (.cons h (Variables.nil rationalRing)) .zero (.mul .zero (.mul (.mul (.mul e0
      e0) e0) e0)) rfl
  have values (n : Nat) (i : Int) := (gridJet_iff (u := v) hh (gridJet h v n i) n i).mpr
    ((RingJet2.ringLaws rationalRingLaws).refl _)
  { later := fun n hn i =>
      let w := curvatureJetRate n i (gridJet h v n i)
      none (eqv_of_certificate (equivalent_symm (scheme n hn i)) (prove rationalRing
          rationalRingLaws (.cons (v n.succ i) (.cons (v n i) (.cons w (.cons k (Variables.nil
          rationalRing))))) (.add .zero e0) (.add (.sub e0 (.add e1 (.mul e2 e3))) (.add e1 (.mul e3
          e2))) rfl)) (prove rationalRing rationalRingLaws (.cons k (Variables.nil rationalRing))
          .zero (.mul .zero (.mul e0 e0)) rfl)
    place := fun n _ i =>
      let a := gridJet h v n i
      And.intro
        (none (eqv_of_certificate (values n i).right.right (prove rationalRing rationalRingLaws
            (.cons (v n (i.add Int.one)) (.cons (v n i) (.cons a.j1 (.cons h (.cons a.j2
            (Variables.nil rationalRing)))))) (.add .zero e0) (.add (.sub e0 (.add (.add (.add e1
            (.mul e2 e3)) (.mul e4 (.mul e3 e3))) (.mul .zero (.mul (.mul e3 e3) e3))))
            (.add (.add e1 (.mul e2 e3)) (.mul e4 (.mul e3 e3)))) rfl)) fourth)
        (none (eqv_of_certificate (values n i).left (prove rationalRing rationalRingLaws (.cons
            (v n (i.sub Int.one)) (.cons (v n i) (.cons a.j1 (.cons h (.cons a.j2 (Variables.nil
            rationalRing)))))) (.add .zero e0) (.add (.sub e0 (.add (.add (.add e1 (.mul e2
            (.neg e3))) (.mul e4 (.mul (.neg e3) (.neg e3)))) (.mul .zero (.mul (.mul (.neg e3)
            (.neg e3)) (.neg e3))))) (.add (.add e1 (.mul e2 (.neg e3))) (.mul e4 (.mul (.neg e3)
            (.neg e3))))) rfl)) fourth)
    equation := fun n _ i =>
      let a := gridJet h v n i
      let w := curvatureJetRate n i a
      none (eqv_of_certificate (equivalent_symm (curvatureRate_mul a.j1 a.j2)) (prove rationalRing
          rationalRingLaws (.cons w (.cons a.j1 (.cons a.j2 (Variables.nil rationalRing))))
          (.add .zero (.mul e0 (.add .one (.mul e1 e1)))) (.add (.sub (.mul e0 (.add .one (.mul e1
          e1))) (.add e2 e2)) (.add e2 e2)) rfl)) (prove rationalRing rationalRingLaws (.cons h
          (Variables.nil rationalRing)) .zero (.mul .zero (.mul e0 e0)) rfl)
    second := second
    third := fun _ _ _ => none (equivalent_refl zero) (equivalent_refl zero) }

end Omega.GridScheme
