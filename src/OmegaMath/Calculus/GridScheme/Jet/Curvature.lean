/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Flow.Curvature
public import OmegaMath.Calculus.GridScheme.Jet.Error

/-!
Omega original.

The jet scheme `u(n + 1, j) = u(n, j) + k 2 a₂ / (1 + a₁²)` for the curvature flow
`u_t = u_xx / (1 + u_x²)` of a graph. The values stay rational, and no arctangent is needed. The
scheme is the standard explicit scheme with the central difference quotients. It is not in
divergence form, and the maximum of the difference of two solutions can grow. Let `G` bound the
second coefficient `u_xx / 2` of one of the two solutions, and let `E` bound the error. If
`2 k ≤ h²` and `G E + (G h)² ≤ 1`, the error grows only by the residual. Two solutions are compared
without any bound of their slopes.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

variable {h k T G E m τ : FiniteRatio} {u v : Nat → Int → FiniteRatio}

/-- The rate `2 a₂ / (1 + a₁²)` of the curvature flow at a jet. -/
def curvatureJetRate (_ : Nat) (_ : Int) (a : RingJet2 FiniteRatio) : FiniteRatio :=
  curvatureRate (a.j1) (a.j2)

/-- The number `1 / (1 + b²)` lies between zero and one and is the inverse of `1 + b²`. -/
theorem inv_one_add_square (b : FiniteRatio) :
    And (Equivalent ((one.add (b.mul b)).mul (one.add (b.mul b)).inv) one)
      (And (Le zero (one.add (b.mul b)).inv) (Le (one.add (b.mul b)).inv one)) :=
  let A := (one.add (b.mul b))
  have e : Equivalent (A.mul A.inv) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos (one_add_square_pos b))
  have hW : Le zero A.inv := FiniteRatio.inv_nonneg (one_add_square_pos b).left
  And.intro e (And.intro hW ((le_of_certificate (add_le_add (le_of_equivalent e) (mul_nonneg
      (square_nonneg b) hW)) (prove rationalRing rationalRingLaws (.cons A.inv (.cons b
      (Variables.nil rationalRing))) (.add e0 (.add .one (.mul (.mul e1 e1) e0))) (.add .one
      (.add (.mul (.add .one (.mul e1 e1)) e0) .zero)) rfl))))

/-- The rate depends only on the values of the coefficients. -/
theorem curvatureRate_congr {a b c d : FiniteRatio} (h : Equivalent a b) (g : Equivalent c d) :
    Equivalent (curvatureRate a c) (curvatureRate b d) :=
  mul_congr (add_congr g g)
    (FiniteRatio.inv_congr (add_congr (equivalent_refl one) (mul_congr h h)))

/-- **The difference of two rates.** With `ν = 2 / (1 + a²)` the rates of the curvature flow for the
coefficients `a`, `c` and `b`, `d` satisfy
`2 c / (1 + a²) - 2 d / (1 + b²) = ν (c - d) - ν d (a + b) (a - b) / (1 + b²)`. -/
theorem curvatureRate_sub (a c b d : FiniteRatio) :
    let W := (one.add (a.mul a)).inv
    let V := (one.add (b.mul b)).inv
    Equivalent ((curvatureRate a c).sub (curvatureRate b d))
      (((W.add W).mul (c.sub d)).sub ((((W.add W).mul (d.mul (a.add b))).mul V).mul (a.sub b))) :=
  let W := (one.add (a.mul a)).inv
  let V := (one.add (b.mul b)).inv
  (eqv_of_certificate (add_congr (equivalent_symm (mul_congr (equivalent_refl ((d.add d).mul W))
      (inv_one_add_square b).left)) (mul_congr (equivalent_refl ((d.add d).mul V))
      (inv_one_add_square a).left)) (prove rationalRing rationalRingLaws (.cons c (.cons W (.cons d
      (.cons V (.cons b (.cons a (Variables.nil rationalRing))))))) (.add (.sub (.mul (.add e0 e0)
      e1) (.mul (.add e2 e2) e3)) (.add (.mul (.mul (.add e2 e2) e1) (.mul (.add .one (.mul e4 e4))
      e3)) (.mul (.mul (.add e2 e2) e3) .one))) (.add (.sub (.mul (.add e1 e1) (.sub e0 e2))
      (.mul (.mul (.mul (.add e1 e1) (.mul e2 (.add e5 e4))) e3) (.sub e5 e4)))
      (.add (.mul (.mul (.add e2 e2) e1) .one) (.mul (.mul (.add e2 e2) e3) (.mul (.add .one
      (.mul e5 e5)) e1)))) rfl))

/-- **Comparison of two rates of the curvature flow.** Let `2 k ≤ h²`, and let the jets satisfy
`h |b₂ (a₁ + b₁)| ≤ 1 + b₁²`. Then the rates at `a` and `b` satisfy the comparison with `Λ = 0` in
both directions. -/
theorem curvatureJetRate_below {a b : RingJet2 FiniteRatio} (hk : Le zero k)
    (steps : Le ((one.add one).mul k) (h.mul h))
    (flat : Le (h.mul (b.j2.mul (a.j1.add b.j1)).abs) (one.add (b.j1.mul b.j1))) :
    And (RateBelow h k zero ((curvatureRate (a.j1) (a.j2)).sub (curvatureRate (b.j1) (b.j2))) a b)
      (RateBelow h k zero ((curvatureRate (b.j1) (b.j2)).sub (curvatureRate (a.j1) (a.j2))) b a) :=
  let x := a.j1
  let c := a.j2
  let y := b.j1
  let d := b.j2
  let W := (one.add (x.mul x)).inv
  let V := (one.add (y.mul y)).inv
  let p := (d.mul (x.add y))
  let z := (x.sub y)
  have eV := inv_one_add_square y
  have eW := inv_one_add_square x
  have hν : Le zero (W.add W) := add_nonneg eW.right.left eW.right.left
  have hVp : Le zero ((W.add W).mul V) := mul_nonneg hν eV.right.left
  have hM : Le zero (((W.add W).mul V).mul p.abs) := mul_nonneg hVp (FiniteRatio.abs_nonneg p)
  have transport : Le (h.mul (((W.add W).mul V).mul p.abs)) (W.add W) :=
    le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left hVp flat) (le_of_equivalent (mul_congr
        (equivalent_refl (W.add W)) eV.left))) (prove rationalRing rationalRingLaws (.cons h (.cons
        W (.cons V (.cons p.abs (.cons y (Variables.nil rationalRing)))))) (.add (.mul e0
        (.mul (.mul (.add e1 e1) e2) e3)) (.add (.mul (.mul (.add e1 e1) e2) (.add .one (.mul e4
        e4))) (.mul (.add e1 e1) .one))) (.add (.add e1 e1) (.add (.mul (.mul (.add e1 e1) e2)
        (.mul e0 e3)) (.mul (.add e1 e1) (.mul (.add .one (.mul e4 e4)) e2)))) rfl)
  have bound : Le (k.mul (W.add W)) (h.mul h) := le_of_certificate (add_le_add steps (add_le_add
      (mul_le_mul_of_nonneg_left hk eW.right.right) (mul_le_mul_of_nonneg_left hk eW.right.right)))
      (prove rationalRing rationalRingLaws (.cons k (.cons W (.cons h (Variables.nil
      rationalRing)))) (.add (.mul e0 (.add e1 e1)) (.add (.mul e2 e2) (.add (.mul e0 .one) (.mul e0
      .one)))) (.add (.mul e2 e2) (.add (.mul (.add .one .one) e0) (.add (.mul e0 e1) (.mul e0
      e1)))) rfl)
  have split : Equivalent (p.mul z).abs (p.abs.mul z.abs) := FiniteRatio.abs_mul p z
  have rate : Equivalent ((curvatureRate x c).sub (curvatureRate y d))
      (((W.add W).mul (c.sub d)).sub ((((W.add W).mul p).mul V).mul (x.sub y))) := curvatureRate_sub
          x c y d
  have rate₁ : Equivalent ((curvatureRate y d).sub (curvatureRate x c))
      (((W.add W).mul (d.sub c)).add ((((W.add W).mul p).mul V).mul (x.sub y))) :=
    eqv_of_certificate (equivalent_symm rate) (prove rationalRing rationalRingLaws (.cons
        (curvatureRate y d) (.cons (curvatureRate x c) (.cons W (.cons d (.cons c (.cons p (.cons V
        (.cons x (.cons y (Variables.nil rationalRing)))))))))) (.add (.sub e0 e1) (.sub e1 e0))
        (.add (.add (.mul (.add e2 e2) (.sub e3 e4)) (.mul (.mul (.mul (.add e2 e2) e5) e6) (.sub e7
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
        (.sub (.mul (.add e2 e2) (.sub e4 e3)) (.mul (.mul (.mul (.add e2 e2) e5) e6) (.sub e7
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))) rfl)
  And.intro
    (Exists.intro _ (Exists.intro _ (And.intro hM (And.intro transport (And.intro bound
      ((le_of_certificate (add_le_add (le_of_equivalent rate) (mul_le_mul_of_nonneg_left hVp
          (le_trans (FiniteRatio.neg_le_abs (p.mul z)) (le_of_equivalent split)))) (prove
          rationalRing rationalRingLaws (.cons (curvatureRate x c) (.cons (curvatureRate y d) (.cons
          W (.cons c (.cons d (.cons p (.cons V (.cons x (.cons y (.cons p.abs (.cons z.abs (.cons
          (a.j0.sub b.j0).abs (Variables.nil rationalRing))))))))))))) (.add (.sub e0 e1)
          (.add (.sub (.mul (.add e2 e2) (.sub e3 e4)) (.mul (.mul (.mul (.add e2 e2) e5) e6)
          (.sub e7 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
          (.mul (.mul (.add e2 e2) e6)
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))))) (.add (.add (.add (.mul .zero
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))) (.mul (.mul (.mul (.add e2 e2) e6)
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))) (.mul (.add e2 e2) (.sub e3 e4))) (.add (.sub e0 e1)
          (.mul (.mul (.add e2 e2) e6) (.neg (.mul e5 (.sub e7
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
          rfl))))))))
    (Exists.intro _ (Exists.intro _ (And.intro hM (And.intro transport (And.intro bound
      ((le_of_certificate (add_le_add (le_of_equivalent rate₁) (mul_le_mul_of_nonneg_left hVp
          (le_trans (FiniteRatio.le_abs_self (p.mul z)) (le_trans (le_of_equivalent split)
          (le_of_equivalent (mul_congr (equivalent_refl p.abs) (FiniteRatio.abs_sub_comm x y)))))))
          (prove rationalRing rationalRingLaws (.cons (curvatureRate y d) (.cons (curvatureRate x c)
          (.cons W (.cons d (.cons c (.cons p (.cons V (.cons x (.cons y (.cons p.abs (.cons (y.sub
          x).abs (.cons (b.j0.sub a.j0).abs (Variables.nil rationalRing))))))))))))) (.add (.sub e0
          e1) (.add (.add (.mul (.add e2 e2) (.sub e3 e4)) (.mul (.mul (.mul (.add e2 e2) e5) e6)
          (.sub e7 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
          (.mul (.mul (.add e2 e2) e6)
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))))) (.add (.add (.add (.mul .zero
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))) (.mul (.mul (.mul (.add e2 e2) e6)
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))) (.mul (.add e2 e2) (.sub e3 e4))) (.add (.sub e0 e1)
          (.mul (.mul (.add e2 e2) e6) (.mul e5 (.sub e7
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
          rfl))))))))

/-- **The condition on the curvature.** If `|d| ≤ G`, `h |x - y| ≤ E` and `G E + (G h)² ≤ 1`, then
`h |d (x + y)| ≤ 1 + y²`. The slopes `x` and `y` may be arbitrarily large. -/
theorem curvature_room {x y d : FiniteRatio} (hh : Le zero h) (second : Le d.abs G)
    (near : Le (h.mul (x.sub y).abs) E) (room : Le ((G.mul E).add ((G.mul h).mul (G.mul h))) one) :
    Le (h.mul (d.mul (x.add y)).abs) (one.add (y.mul y)) :=
  let t := y.abs
  have hG : Le zero G := nonneg_of_abs_le second
  have sum : Le (x.add y).abs ((x.sub y).abs.add (t.add t)) :=
    abs_le_congr (prove rationalRing rationalRingLaws (.cons x (.cons y (Variables.nil
        rationalRing))) (.add (.sub e0 e1) (.add e1 e1)) (.add e0 e1) rfl)
      (abs_add_le (le_refl _) (abs_add_le (le_refl t) (le_refl t)))
  have product : Le (d.mul (x.add y)).abs (G.mul ((x.sub y).abs.add (t.add t))) := abs_mul_le_mul
      second sum
  have square : Equivalent (t.mul t) (y.mul y) :=
    equivalent_trans (equivalent_symm (FiniteRatio.abs_mul y y))
      (FiniteRatio.abs_of_nonneg (square_nonneg y))
  (le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left hh product) (add_le_add
      (mul_le_mul_of_nonneg_left hG near) (add_le_add room (add_le_add (square_nonneg ((G.mul h).sub
      t)) (le_of_equivalent square))))) (prove rationalRing rationalRingLaws (.cons h (.cons (d.mul
      (x.add y)).abs (.cons G (.cons (x.sub y).abs (.cons t (.cons E (.cons y (Variables.nil
      rationalRing)))))))) (.add (.mul e0 e1) (.add (.mul e0 (.mul e2 (.add e3 (.add e4 e4))))
      (.add (.mul e2 e5) (.add .one (.add (.mul (.sub (.mul e2 e0) e4) (.sub (.mul e2 e0) e4))
      (.mul e6 e6)))))) (.add (.add .one (.mul e6 e6)) (.add (.mul e0 e1) (.add (.mul e2 (.mul e0
      e3)) (.add (.add (.mul e2 e5) (.mul (.mul e2 e0) (.mul e2 e0))) (.add .zero (.mul e4 e4))))))
      rfl))

/-! ### The error -/

/-- **Error of the rounded jet scheme of the curvature flow.** Let `h > 0` and `2 k ≤ h²`. Let `u`
satisfy the scheme `u + k 2 a₂ / (1 + a₁²)` up to the rounding error `k ε`, and let `v` satisfy it
up to `k τ`. Let `m` bound the initial error, and let `G` bound the second coefficients `a₂` of the
jets of `v`. If `G (m + T (τ + ε)) + (G h)² ≤ 1`, then `|u - v| ≤ m + n k (τ + ε)` at every grid
point with `n k ≤ T`. -/
theorem curvatureJet_error_rounded {ε : FiniteRatio} (hh : Lt zero h) (hk : Le zero k)
    (steps : Le ((one.add one).mul k) (h.mul h)) (hτ : Le zero τ) (hε : Le zero ε)
    (room : Le ((G.mul (m.add (T.mul (τ.add ε)))).add ((G.mul h).mul (G.mul h))) one)
    (rounded : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i,
      JetResidual h k ε curvatureJetRate u l i)
    (residual : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i,
      JetResidual h k τ curvatureJetRate v l i)
    (second : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i, Le ((gridJet h v l i).j2).abs G)
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs m) (n : Nat)
    (hn : Le ((ofNat n).mul k) T) (j : Int) :
    Le ((u n j).sub (v n j)).abs (m.add (((ofNat n).mul k).mul (τ.add ε))) :=
  let s := (τ.add ε)
  have inside {l : Nat} (hl : Nat.lt l n) : Le ((ofNat l.succ).mul k) T :=
    le_trans (mul_le_mul_of_nonneg_right hk (ofNat_le hl)) hn
  have bound : Le ((u n j).sub (v n j)).abs (stepMajorant (one.add (k.mul zero)) (k.mul s) m n) :=
    jet_error_rounded (F := curvatureJetRate) hh hk (le_refl zero)
      (fun l hl => rounded l (inside hl)) (fun l hl => residual l (inside hl)) start
      (fun l hl small i =>
        have time : Le (stepMajorant (one.add (k.mul zero)) (k.mul s) m l) (m.add (T.mul s)) :=
          le_of_certificate (add_le_add (le_of_equivalent (stepMajorant_zero k (k.mul s) m l))
              (mul_le_mul_of_nonneg_right (add_nonneg hτ hε) (le_trans (mul_le_mul_of_nonneg_right
              hk (ofNat_le (Nat.le_succ l))) (inside hl)))) (prove rationalRing rationalRingLaws
              (.cons (stepMajorant (one.add (k.mul zero)) (k.mul s) m l) (.cons m (.cons (ofNat l)
              (.cons k (.cons s (.cons T (Variables.nil rationalRing))))))) (.add e0 (.add (.add e1
              (.mul e2 (.mul e3 e4))) (.mul e5 e4))) (.add (.add e1 (.mul e5 e4)) (.add e0
              (.mul (.mul e2 e3) e4))) rfl)
        curvatureJetRate_below hk steps (curvature_room hh.left (second l (inside hl) i)
          (le_trans (gridJet_slope_le hh small i) time) room)) j
  le_trans bound (le_of_equivalent (equivalent_trans (stepMajorant_zero k (k.mul s) m n)
    (prove rationalRing rationalRingLaws (.cons m (.cons (ofNat n) (.cons k (.cons s (Variables.nil
        rationalRing))))) (.add e0 (.mul e1 (.mul e2 e3))) (.add e0 (.mul (.mul e1 e2) e3)) rfl)))

/-- **Error of the jet scheme of the curvature flow.** Let `h > 0` and `2 k ≤ h²`. Let `u` solve the
scheme `u + k 2 a₂ / (1 + a₁²)`, and let `v` satisfy it up to `k τ`. Let `m` bound the initial
error, and let `G` bound the second coefficients `a₂` of the jets of `v`. If
`G (m + T τ) + (G h)² ≤ 1`, then `|u - v| ≤ m + n k τ` at every grid point with `n k ≤ T`. -/
theorem curvatureJet_error (hh : Lt zero h) (hk : Le zero k)
    (steps : Le ((one.add one).mul k) (h.mul h)) (hτ : Le zero τ)
    (room : Le ((G.mul (m.add (T.mul τ))).add ((G.mul h).mul (G.mul h))) one)
    (scheme : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i, JetStep h k curvatureJetRate u l i)
    (residual : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i,
      JetResidual h k τ curvatureJetRate v l i)
    (second : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i, Le ((gridJet h v l i).j2).abs G)
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs m) (n : Nat)
    (hn : Le ((ofNat n).mul k) T) (j : Int) :
    Le ((u n j).sub (v n j)).abs (m.add (((ofNat n).mul k).mul τ)) :=
  le_trans (curvatureJet_error_rounded (ε := zero) hh hk steps hτ (le_refl zero)
      (le_trans (le_of_equivalent (prove rationalRing rationalRingLaws (.cons G (.cons m (.cons T
          (.cons τ (.cons h (Variables.nil rationalRing)))))) (.add (.mul e0 (.add e1 (.mul e2
          (.add e3 .zero)))) (.mul (.mul e0 e4) (.mul e0 e4))) (.add (.mul e0 (.add e1 (.mul e2
          e3))) (.mul (.mul e0 e4) (.mul e0 e4))) rfl)) room)
      (fun l hl i => (scheme l hl i).residual) residual second start n hn j)
    (le_of_equivalent (prove rationalRing rationalRingLaws (.cons m (.cons (ofNat n) (.cons k (.cons
        τ (Variables.nil rationalRing))))) (.add e0 (.mul (.mul e1 e2) (.add e3 .zero))) (.add e0
        (.mul (.mul e1 e2) e3)) rfl))

/-- **Error up to the time `T`.** Under the hypotheses of `curvatureJet_error` the error is at most
the initial error plus `T` times the residual. -/
theorem curvatureJet_error_until (hh : Lt zero h) (hk : Le zero k)
    (steps : Le ((one.add one).mul k) (h.mul h)) (hτ : Le zero τ)
    (room : Le ((G.mul (m.add (T.mul τ))).add ((G.mul h).mul (G.mul h))) one)
    (scheme : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i, JetStep h k curvatureJetRate u l i)
    (residual : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i,
      JetResidual h k τ curvatureJetRate v l i)
    (second : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i, Le ((gridJet h v l i).j2).abs G)
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs m) (n : Nat)
    (hn : Le ((ofNat n).mul k) T) (j : Int) : Le ((u n j).sub (v n j)).abs (m.add (T.mul τ)) :=
  le_trans (curvatureJet_error hh hk steps hτ room scheme residual second start n hn j)
    (add_le_add (le_refl m) (mul_le_mul_of_nonneg_right hτ hn))

/-- **Comparison with a straight line.** Let `h > 0` and `0 ≤ 2 k ≤ h²`. If the initial values of a
solution differ from a line `a + b x` by at most `m`, this holds at all later times. Here no
condition on `m`, on the slope `b` or on the curvature is needed. -/
theorem curvatureJet_line (a b : FiniteRatio) (hh : Lt zero h) (hk : Le zero k)
    (steps : Le ((one.add one).mul k) (h.mul h))
    (scheme : ∀ n i, JetStep h k curvatureJetRate u n i)
    (start : ∀ i, Le ((u Nat.zero i).sub (a.add (b.mul ((FiniteRatio.ofInt i).mul h)))).abs m)
    (n : Nat) (j : Int) : Le ((u n j).sub (a.add (b.mul ((FiniteRatio.ofInt j).mul h)))).abs m :=
  let v : Nat → Int → FiniteRatio := fun _ i => (a.add (b.mul ((FiniteRatio.ofInt i).mul h)))
  let g := halfInv h
  have flat (l : Nat) (i : Int) : Equivalent (gridJet h v l i).j2 zero :=
    let x := FiniteRatio.ofInt i
    let y := FiniteRatio.ofInt (i.add Int.one)
    let z := FiniteRatio.ofInt (i.sub Int.one)
    (eqv_of_certificate (add_congr (mul_congr (equivalent_refl ((b.mul h).mul ((g.mul g).add (g.mul
        g)))) (ofInt_succ i)) (mul_congr (equivalent_refl ((b.mul h).mul ((g.mul g).add (g.mul g))))
        (ofInt_pred i))) (prove rationalRing rationalRingLaws (.cons a (.cons b (.cons y (.cons h
        (.cons x (.cons z (.cons g (Variables.nil rationalRing))))))))
        (.add (.mul (.add (.sub (.add e0 (.mul e1 (.mul e2 e3))) (.add e0 (.mul e1 (.mul e4 e3))))
        (.sub (.add e0 (.mul e1 (.mul e5 e3))) (.add e0 (.mul e1 (.mul e4 e3))))) (.add (.mul e6 e6)
        (.mul e6 e6))) (.add (.mul (.mul (.mul e1 e3) (.add (.mul e6 e6) (.mul e6 e6))) (.add e4
        .one)) (.mul (.mul (.mul e1 e3) (.add (.mul e6 e6) (.mul e6 e6))) (.sub e4 .one))))
        (.add .zero (.add (.mul (.mul (.mul e1 e3) (.add (.mul e6 e6) (.mul e6 e6))) e2)
        (.mul (.mul (.mul e1 e3) (.add (.mul e6 e6) (.mul e6 e6))) e5))) rfl))
  have none {x : FiniteRatio} (e : Equivalent zero x) : Le x.abs zero :=
    abs_le_congr e (le_of_equivalent (FiniteRatio.abs_of_nonneg (le_refl zero)))
  le_trans (curvatureJet_error (T := ((ofNat n).mul k)) (G := zero) (τ := zero) (u := u) (v := v) hh
      hk steps (le_refl zero)
      (le_trans (le_of_equivalent (prove rationalRing rationalRingLaws (.cons m (.cons (ofNat n)
          (.cons k (.cons h (Variables.nil rationalRing))))) (.add (.mul .zero (.add e0
          (.mul (.mul e1 e2) .zero))) (.mul (.mul .zero e3) (.mul .zero e3))) .zero rfl))
        FiniteRatio.zero_le_one)
      (fun l _ => scheme l)
      (fun l _ i =>
        let W := (one.add ((gridJet h v l i).j1.mul (gridJet h v l i).j1)).inv
        let c := (gridJet h v l i).j2
        let w := v l i
        le_trans (none (eqv_of_certificate (mul_congr (equivalent_refl ((k.mul W).add (k.mul W)))
            (flat l i)) (prove rationalRing rationalRingLaws (.cons k (.cons W (.cons w (.cons c
            (Variables.nil rationalRing))))) (.add .zero (.mul (.add (.mul e0 e1) (.mul e0 e1))
            .zero)) (.add (.sub e2 (.add e2 (.mul e0 (.mul (.add e3 e3) e1)))) (.mul (.add (.mul e0
            e1) (.mul e0 e1)) e3)) rfl)))
          (le_of_equivalent (prove rationalRing rationalRingLaws (.cons k (Variables.nil
              rationalRing)) .zero (.mul e0 .zero) rfl)))
      (fun l _ i => none (equivalent_symm (flat l i))) start n (le_refl _) j)
    (le_of_equivalent (prove rationalRing rationalRingLaws (.cons m (.cons (ofNat n) (.cons k
        (Variables.nil rationalRing)))) (.add e0 (.mul (.mul e1 e2) .zero)) e0 rfl))

/-! ### The relation to the scheme in divergence form -/

/-- **The one-sided slopes and the jet.** The slope to the right of a grid point is `a₁ + h a₂`, and
the slope to its left is `a₁ - h a₂`. -/
theorem gridSlope_eq_jet (hh : Lt zero h) (u : Nat → Int → FiniteRatio) (n : Nat) (j : Int) :
    And (Equivalent (gridSlope h u n j) ((gridJet h u n j).j1.add (h.mul (gridJet h u n j).j2)))
      (Equivalent (gridSlope h u n ((j.sub Int.one)))
        ((gridJet h u n j).j1.sub (h.mul (gridJet h u n j).j2))) :=
  let H := h.inv
  let g := halfInv h
  let x := u n (j.sub Int.one)
  let y := u n j
  let z := u n (j.add Int.one)
  have back : Equivalent (u n ((j.sub Int.one).add Int.one)) y :=
    same_place rationalRingLaws (u n) (prove intRing intRingLaws (.cons j (Variables.nil intRing))
        (.add (.sub e0 .one) .one) e0 rfl)
  have unit : Equivalent ((h.add h).mul g) one := halfInv_unit hh
  have eg : Equivalent H (g.add g) := equivalent_symm (halfInv_double h)
  And.intro
    (eqv_of_certificate (add_congr (mul_congr (equivalent_refl (z.sub y)) eg) (equivalent_symm
        (mul_congr (equivalent_refl (((z.sub y).add (x.sub y)).mul g)) unit))) (prove rationalRing
        rationalRingLaws (.cons z (.cons y (.cons H (.cons g (.cons x (.cons h (Variables.nil
        rationalRing))))))) (.add (.mul (.sub e0 e1) e2) (.add (.mul (.sub e0 e1) (.add e3 e3))
        (.mul (.mul (.add (.sub e0 e1) (.sub e4 e1)) e3) (.mul (.add e5 e5) e3))))
        (.add (.add (.mul (.sub e0 e4) e3) (.mul e5 (.mul (.add (.sub e0 e1) (.sub e4 e1))
        (.add (.mul e3 e3) (.mul e3 e3))))) (.add (.mul (.sub e0 e1) e2)
        (.mul (.mul (.add (.sub e0 e1) (.sub e4 e1)) e3) .one))) rfl))
    (eqv_of_certificate (add_congr (mul_congr (equivalent_refl (y.sub x)) eg) (add_congr (mul_congr
        back (equivalent_refl H)) (mul_congr (equivalent_refl (((z.sub y).add (x.sub y)).mul g))
        unit))) (prove rationalRing rationalRingLaws (.cons (u n ((j.sub Int.one).add Int.one))
        (.cons x (.cons H (.cons y (.cons g (.cons z (.cons h (Variables.nil rationalRing))))))))
        (.add (.mul (.sub e0 e1) e2) (.add (.mul (.sub e3 e1) (.add e4 e4)) (.add (.mul e3 e2)
        (.mul (.mul (.add (.sub e5 e3) (.sub e1 e3)) e4) .one)))) (.add (.sub (.mul (.sub e5 e1) e4)
        (.mul e6 (.mul (.add (.sub e5 e3) (.sub e1 e3)) (.add (.mul e4 e4) (.mul e4 e4)))))
        (.add (.mul (.sub e3 e1) e2) (.add (.mul e0 e2) (.mul (.mul (.add (.sub e5 e3) (.sub e1 e3))
        e4) (.mul (.add e6 e6) e4))))) rfl))

/-- **The scheme in divergence form is a jet scheme with another rate.** For a flux `A` with a
bounded slope it is the jet scheme with the rate `(A(a₁ + h a₂) - A(a₁ - h a₂)) / h`. The jet scheme
of the curvature flow has the rate `2 a₂ / (1 + a₁²)` instead. -/
theorem flowStep_iff_jetStep {α : FiniteRatio} {A : FiniteRatio → FiniteRatio}
    (hA : SlopeWithin α A) (hh : Lt zero h) (u : Nat → Int → FiniteRatio) (n : Nat) (j : Int) :
    Iff (FlowStep h k (fun _ _ => A) u (fun _ _ => zero) n j)
      (JetStep h k (fun _ _ a =>
        (((A (a.j1.add (h.mul a.j2))).sub (A (a.j1.sub (h.mul a.j2)))).mul h.inv)) u n j) :=
  let H := h.inv
  let a := gridJet h u n j
  let s := A (gridSlope h u n j)
  let t := A (gridSlope h u n (j.sub Int.one))
  let s' := A (a.j1.add (h.mul a.j2))
  let t' := A (a.j1.sub (h.mul a.j2))
  have slopes := gridSlope_eq_jet hh u n j
  have same : Equivalent (((u n j).add ((k.mul H).mul (s.sub t))).add zero) ((u n j).add (k.mul
      ((s'.sub t').mul H))) :=
    eqv_of_certificate (add_congr (mul_congr (equivalent_refl (k.mul H)) (hA.congr slopes.left))
        (equivalent_symm (mul_congr (equivalent_refl (k.mul H)) (hA.congr slopes.right)))) (prove
        rationalRing rationalRingLaws (.cons (u n j) (.cons k (.cons H (.cons s (.cons t (.cons s'
        (.cons t' (Variables.nil rationalRing)))))))) (.add (.add (.add e0 (.mul (.mul e1 e2)
        (.sub e3 e4))) .zero) (.add (.mul (.mul e1 e2) e5) (.mul (.mul e1 e2) e4))) (.add (.add e0
        (.mul e1 (.mul (.sub e5 e6) e2))) (.add (.mul (.mul e1 e2) e3) (.mul (.mul e1 e2) e6))) rfl)
  Iff.intro (fun e => equivalent_trans e same) (fun e => equivalent_trans e (equivalent_symm same))

/-- **The distance of the two rates.** Let `0 < h ≤ 1`, let `|a₂| ≤ G`, and let `A` have the
increments of the arctangent within `η`. The rate `(A(a₁ + h a₂) - A(a₁ - h a₂)) / h` of the scheme
in divergence form and the rate `2 a₂ / (1 + a₁²)` of the jet scheme differ by at most
`C h² + η / h` with `C = 4 G³ + 64 G³ / 3`, for every slope `a₁`. -/
theorem curvatureRates_near {η : FiniteRatio} {A : FiniteRatio → FiniteRatio}
    (hA : ArctanWithin η A) (hη : Le zero η) (hh : Lt zero h) (h₁ : Le h one)
    {a : RingJet2 FiniteRatio} (second : Le (a.j2).abs G) :
    Le ((((A (a.j1.add (h.mul a.j2))).sub (A (a.j1.sub (h.mul a.j2)))).mul h.inv).sub (curvatureRate
        (a.j1) (a.j2))).abs
      (((fluxConstant G zero zero (G.add zero)).mul (h.mul h)).add (η.mul h.inv)) :=
  let H := h.inv
  let b := a.j1
  let c := a.j2
  let w := curvatureRate b c
  let C := fluxConstant G zero zero (G.add zero)
  let s := A ((b.add zero).add (h.mul c))
  let t := A ((b.add zero).sub (h.mul c))
  let s' := A (b.add (h.mul c))
  let t' := A (b.sub (h.mul c))
  have nothing {x : FiniteRatio} (e : Equivalent zero x) : Le zero.abs x :=
    le_trans (le_of_equivalent (FiniteRatio.abs_of_nonneg (le_refl zero))) (le_of_equivalent e)
  have unit : Equivalent (h.mul H) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hh)
  have es : Equivalent s s' := hA.slope.congr (prove rationalRing rationalRingLaws (.cons b (.cons h
      (.cons c (Variables.nil rationalRing)))) (.add (.add e0 .zero) (.mul e1 e2)) (.add e0 (.mul e1
      e2)) rfl)
  have et : Equivalent t t' := hA.slope.congr (prove rationalRing rationalRingLaws (.cons b (.cons h
      (.cons c (Variables.nil rationalRing)))) (.sub (.add e0 .zero) (.mul e1 e2)) (.sub e0 (.mul e1
      e2)) rfl)
  have flux : Le ((s.sub t).sub (h.mul w)).abs ((C.mul ((h.mul h).mul h)).add η) :=
    curvature_flux (S := zero) (Q := zero) (r := zero) hA hη hh.left h₁ (curvatureRate_mul b c)
      second (nothing (prove rationalRing rationalRingLaws (.cons h (Variables.nil rationalRing))
          .zero (.mul .zero (.mul e0 e0)) rfl)) (nothing (prove rationalRing rationalRingLaws (.cons
          h (Variables.nil rationalRing)) .zero (.mul .zero (.mul (.mul e0 e0) e0)) rfl)) (le_refl
          zero)
      (le_refl zero) (prove rationalRing rationalRingLaws (.cons h (.cons c (Variables.nil
          rationalRing))) (.mul e0 e1) (.add (.mul e1 e0) .zero) rfl)
  abs_le_congr
    (eqv_of_certificate (add_congr (equivalent_symm (mul_congr unit (equivalent_refl w))) (add_congr
        (mul_congr es (equivalent_refl H)) (equivalent_symm (mul_congr et (equivalent_refl H)))))
        (prove rationalRing rationalRingLaws (.cons H (.cons s (.cons t (.cons h (.cons w (.cons s'
        (.cons t' (Variables.nil rationalRing)))))))) (.add (.mul e0 (.sub (.sub e1 e2) (.mul e3
        e4))) (.add (.mul (.mul e3 e0) e4) (.add (.mul e5 e0) (.mul e2 e0))))
        (.add (.sub (.mul (.sub e5 e6) e0) e4) (.add (.mul .one e4) (.add (.mul e1 e0) (.mul e6
        e0)))) rfl))
    (le_trans (abs_mul_le (FiniteRatio.inv_nonneg hh.left) flux)
      (le_of_equivalent (eqv_of_certificate (mul_congr unit (equivalent_refl (C.mul (h.mul h))))
          (prove rationalRing rationalRingLaws (.cons H (.cons C (.cons h (.cons η (Variables.nil
          rationalRing))))) (.add (.mul e0 (.add (.mul e1 (.mul (.mul e2 e2) e2)) e3)) (.mul .one
          (.mul e1 (.mul e2 e2)))) (.add (.add (.mul e1 (.mul e2 e2)) (.mul e3 e0)) (.mul (.mul e2
          e0) (.mul e1 (.mul e2 e2)))) rfl))))

end Omega.GridScheme
