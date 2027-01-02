/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Data.FiniteRatio.NatDiv
public import OmegaMath.Calculus.GridScheme.Bounds
public import OmegaMath.Calculus.GridScheme.Jet.Values

/-!
Omega original.

The explicit scheme `u(n + 1, j) = u(n, j) + k F(a)` for the equation `u_t = F(u, u_x, u_xx / 2)`,
where `a` is the jet of the three values of the level `n` at `j - 1`, `j`, `j + 1`. Every scheme
with three points has this form. The error of one step is bounded by comparing the rates `F` at two
jets: the difference of the rates may contain the difference of the second coefficients with a
factor `ν`, and the difference of the first coefficients with a factor of at most `ν / h`. This is
the condition under which the second difference controls the first.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat pow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

variable {h k Λ m τ : FiniteRatio} {F : Nat → Int → RingJet2 FiniteRatio → FiniteRatio}
  {u v : Nat → Int → FiniteRatio}

/-! ### The jets of a grid function -/

/-- The inverse `1 / (2 h)` of the doubled step. -/
def halfInv (h : FiniteRatio) : FiniteRatio := (h.inv.mul oneHalf)

/-- For `h > 0` the number `halfInv h` is the inverse of `2 h`. -/
theorem halfInv_unit (hh : Lt zero h) : Equivalent ((h.add h).mul (halfInv h)) one :=
  let H := h.inv
  have unit : Equivalent (h.mul H) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hh)
  (eqv_of_certificate (add_congr (mul_congr (equivalent_refl (h.mul H)) oneHalf_add) unit) (prove
      rationalRing rationalRingLaws (.cons h (.cons H (.cons oneHalf (Variables.nil rationalRing))))
      (.add (.mul (.add e0 e0) (.mul e1 e2)) (.add (.mul (.mul e0 e1) .one) .one)) (.add .one
      (.add (.mul (.mul e0 e1) (.add e2 e2)) (.mul e0 e1))) rfl))

/-- Twice the number `halfInv h` is the inverse of `h`. -/
theorem halfInv_double (h : FiniteRatio) : Equivalent ((halfInv h).add (halfInv h)) h.inv :=
  let H := h.inv
  (eqv_of_certificate (mul_congr (equivalent_refl H) oneHalf_add) (prove rationalRing
      rationalRingLaws (.cons H (.cons oneHalf (Variables.nil rationalRing))) (.add (.add (.mul e0
      e1) (.mul e0 e1)) (.mul e0 .one)) (.add e0 (.mul e0 (.add e1 e1))) rfl))

/-- The jet of the values of the level `n` at the places `j - 1`, `j`, `j + 1`. Its coefficients are
the value, the central difference quotient, and half of the second difference quotient. -/
def gridJet (h : FiniteRatio) (u : Nat → Int → FiniteRatio) (n : Nat) (j : Int) :
    RingJet2 FiniteRatio :=
  threeJet rationalRing (halfInv h) (u n ((j.sub Int.one))) (u n j) (u n ((j.add Int.one)))

/-- The grid jet is the only jet with the three values of the level at the distances `-h`, `0`,
`h`. -/
theorem gridJet_iff (hh : Lt zero h) (a : RingJet2 FiniteRatio) (n : Nat) (j : Int) :
    Iff (HasValues rationalRing h a (u n ((j.sub Int.one))) (u n j) (u n ((j.add Int.one))))
      (RingJet2.Equivalent rationalRing a (gridJet h u n j)) :=
  hasValues_iff rationalRingLaws (halfInv_unit hh) a _ _ _

/-! ### The scheme -/

/-- The equation of the jet scheme at `(n, j)` for the rate `F`: the new value is the old value plus
`k` times the rate at the jet of the three neighbouring values. -/
def JetStep (h k : FiniteRatio) (F : Nat → Int → RingJet2 FiniteRatio → FiniteRatio)
    (u : Nat → Int → FiniteRatio) (n : Nat) (j : Int) : Prop :=
  Equivalent (u n.succ j) ((u n j).add (k.mul (F n j (gridJet h u n j))))

/-- The values `v` satisfy the equation of the jet scheme at `(n, j)` up to `k τ`. -/
def JetResidual (h k τ : FiniteRatio) (F : Nat → Int → RingJet2 FiniteRatio → FiniteRatio)
    (v : Nat → Int → FiniteRatio) (n : Nat) (j : Int) : Prop :=
  Le ((v n.succ j).sub ((v n j).add (k.mul (F n j (gridJet h v n j))))).abs (k.mul τ)

/-- A solution of the scheme satisfies it up to zero. -/
theorem JetStep.residual {n : Nat} {j : Int} (e : JetStep h k F u n j) :
    JetResidual h k zero F u n j :=
  let w := ((u n j).add (k.mul (F n j (gridJet h u n j))))
  have e : Equivalent (u n.succ j) w := e
  abs_le_congr (x := zero) (eqv_of_certificate (equivalent_symm e) (prove rationalRing
      rationalRingLaws (.cons (u n.succ j) (.cons w (Variables.nil rationalRing))) (.add .zero e0)
      (.add (.sub e0 e1) e1) rfl))
    (le_trans (le_of_equivalent (FiniteRatio.abs_of_nonneg (le_refl zero)))
      (le_of_equivalent (prove rationalRing rationalRingLaws (.cons k (Variables.nil rationalRing))
          .zero (.mul e0 .zero) rfl)))

/-- The solution of the jet scheme with the initial values `w`. -/
def jetSolution (h k : FiniteRatio) (F : Nat → Int → RingJet2 FiniteRatio → FiniteRatio)
    (w : Int → FiniteRatio) (n : Nat) : Int → FiniteRatio :=
  Nat.rec (motive := fun _ => Int → FiniteRatio) w
    (fun n y j => ((y j).add (k.mul (F n j (gridJet h (fun _ => y) n j))))) n

/-- The solution satisfies the scheme at every grid point, for every rate `F`. -/
theorem jetSolution_step (h k : FiniteRatio)
    (F : Nat → Int → RingJet2 FiniteRatio → FiniteRatio) (w : Int → FiniteRatio) (n : Nat)
    (j : Int) : JetStep h k F (jetSolution h k F w) n j := equivalent_refl _

/-- **Every scheme with three points is a jet scheme.** Let `h` and `k` be positive, and let `G`
respect the equality of its three arguments. The scheme
`u(n + 1, j) = G(u(n, j - 1), u(n, j), u(n, j + 1))` is the jet scheme with the rate
`F(a) = (G(x, y, z) - y) / k`, where `x`, `y`, `z` are the values of the jet `a` at `-h`, `0`, `h`.
So the form of a jet scheme alone is no restriction. The choice of the rate `F` is. -/
theorem threePoint_iff_jetStep {G : FiniteRatio → FiniteRatio → FiniteRatio → FiniteRatio}
    (hh : Lt zero h) (hk : Lt zero k)
    (respects : ∀ x y z x' y' z', Equivalent x x' → Equivalent y y' → Equivalent z z' →
      Equivalent (G x y z) (G x' y' z')) (n : Nat) (j : Int) :
    Iff (Equivalent (u n.succ j) (G (u n ((j.sub Int.one))) (u n j) (u n ((j.add Int.one)))))
      (JetStep h k (fun _ _ a => (((G (jetValue rationalRing a h.neg) (jetValue rationalRing a zero)
          (jetValue rationalRing a h)).sub (jetValue rationalRing a zero)).mul k.inv)) u n j) :=
  let a := gridJet h u n j
  let x := jetValue rationalRing a h.neg
  let y := jetValue rationalRing a zero
  let z := jetValue rationalRing a h
  let g := G x y z
  let K := k.inv
  have v := (gridJet_iff hh a n j).mpr ((RingJet2.ringLaws rationalRingLaws).refl a)
  have same : Equivalent g (G (u n (j.sub Int.one)) (u n j) (u n (j.add Int.one))) :=
    respects _ _ _ _ _ _ v.left v.right.left v.right.right
  have unit : Equivalent (k.mul K) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hk)
  have rate : Equivalent ((u n j).add (k.mul ((g.sub y).mul K))) g :=
    eqv_of_certificate (add_congr (mul_congr unit (equivalent_refl (g.sub y))) (equivalent_symm
        v.right.left)) (prove rationalRing rationalRingLaws (.cons (u n j) (.cons k (.cons g (.cons
        y (.cons K (Variables.nil rationalRing)))))) (.add (.add e0 (.mul e1 (.mul (.sub e2 e3)
        e4))) (.add (.mul .one (.sub e2 e3)) e3)) (.add e2 (.add (.mul (.mul e1 e4) (.sub e2 e3))
        e0)) rfl)
  Iff.intro (fun e => equivalent_trans e (equivalent_symm (equivalent_trans rate same)))
    (fun e => equivalent_trans e (equivalent_trans rate same))

/-! ### One step -/

/-- The absolute value of a number is the number or its negative. -/
theorem abs_cases (x : FiniteRatio) : Or (Equivalent x.abs x) (Equivalent x.abs x.neg) :=
  (FiniteRatio.le_total zero x).elim (fun l => Or.inl (FiniteRatio.abs_of_nonneg l))
    (fun l => Or.inr (FiniteRatio.abs_of_nonpos l))

/-- The difference `x` of two rates at the jets `a` and `b` is bounded from above by
`Λ |a₀ - b₀| + M |a₁ - b₁| + ν (a₂ - b₂)`, with numbers `M ≥ 0` and `ν` such that `h M ≤ ν` and
`k ν ≤ h²`. -/
def RateBelow (h k Λ x : FiniteRatio) (a b : RingJet2 FiniteRatio) : Prop :=
  Exists fun M => Exists fun ν => And (Le zero M) (And (Le (h.mul M) ν) (And (Le (k.mul ν) (h.mul
      h))
    (Le x (((Λ.mul (a.j0.sub b.j0).abs).add (M.mul (a.j1.sub b.j1).abs)).add (ν.mul (a.j2.sub
        b.j2))))))

/-- **One step.** If the differences `x`, `y`, `z` at the three places have absolute values of at
most `E`, and the difference `X` of the rates satisfies the comparison with `M`, `ν` and `Λ ≥ 0`,
then `y + k X` is at most `(1 + k Λ) E`. -/
theorem jet_step_le {M ν E X x y z g : FiniteRatio} (hk : Le zero k) (hΛ : Le zero Λ)
    (hg : Equivalent ((h.add h).mul g) one) (hM : Le zero M) (transport : Le (h.mul M) ν)
    (hh : Le zero h) (steps : Le (k.mul ν) (h.mul h)) (left : Le x E) (here : Le (y).abs E)
    (right : Le z E)
    (rate : Le X (((Λ.mul y.abs).add (M.mul ((z.sub x).mul g).abs)).add (ν.mul (((z.sub y).add
        (x.sub y)).mul ((g.mul g).add (g.mul g)))))) :
    Le (y.add (k.mul X)) ((one.add (k.mul Λ)).mul E) :=
  let d := ((z.sub x).mul g)
  have hy : Le y E := le_of_abs_le here
  have weight : Le zero (k.mul (g.mul g)) := mul_nonneg hk (square_nonneg g)
  have hν : Le zero ν := le_trans (mul_nonneg hh hM) transport
  have p₀ : Le zero ((k.mul Λ).mul (E.sub y.abs)) :=
    mul_nonneg (mul_nonneg hk hΛ) (FiniteRatio.sub_nonneg_iff.mpr here)
  have p₁ : Le zero (((g.mul g).mul ((h.mul h).sub (k.mul ν))).mul (E.sub y)) :=
    mul_nonneg (mul_nonneg (square_nonneg g) (FiniteRatio.sub_nonneg_iff.mpr steps))
      (FiniteRatio.sub_nonneg_iff.mpr hy)
  have less : Le zero (ν.sub (h.mul M)) := FiniteRatio.sub_nonneg_iff.mpr transport
  have more : Le zero (ν.add (h.mul M)) := add_nonneg hν (mul_nonneg hh hM)
  have unit₁ (c : FiniteRatio) : Equivalent (c.mul ((h.add h).mul g)) (c.mul one) :=
    mul_congr (equivalent_refl c) hg
  have unit₂ : Equivalent ((E.sub y).mul (((h.add h).mul g).mul ((h.add h).mul g))) ((E.sub y).mul
      (one.mul one)) :=
    mul_congr (equivalent_refl _) (mul_congr hg hg)
  (abs_cases d).elim
    (fun (e : Equivalent d.abs d) =>
      have p₂ : Le zero ((k.mul (g.mul g)).mul ((ν.add (h.mul M)).mul (E.sub z))) :=
        mul_nonneg weight (mul_nonneg more (FiniteRatio.sub_nonneg_iff.mpr right))
      have p₃ : Le zero ((k.mul (g.mul g)).mul ((ν.sub (h.mul M)).mul (E.sub x))) :=
        mul_nonneg weight (mul_nonneg less (FiniteRatio.sub_nonneg_iff.mpr left))
      (le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left hk rate) (add_le_add
          (le_of_equivalent (mul_congr (equivalent_refl (k.mul M)) e)) (add_le_add p₀ (add_le_add p₁
          (add_le_add p₁ (add_le_add p₁ (add_le_add p₁ (add_le_add p₂ (add_le_add p₂ (add_le_add p₃
          (add_le_add p₃ (add_le_add (le_of_equivalent unit₂) (ge_of_equivalent (unit₁
          (((k.mul M).mul g).mul (z.sub x)))))))))))))))) (prove rationalRing rationalRingLaws
          (.cons y (.cons k (.cons X (.cons Λ (.cons y.abs (.cons M (.cons d.abs (.cons ν (.cons z
          (.cons x (.cons g (.cons E (.cons h (Variables.nil rationalRing))))))))))))))
          (.add (.add e0 (.mul e1 e2)) (.add (.mul e1 (.add (.add (.mul e3 e4) (.mul e5 e6))
          (.mul e7 (.mul (.add (.sub
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) e0)
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
          e0)) (.add (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero))))))))))))
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))))))) (.add (.mul (.mul e1 e5)
          (.mul (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))) (.add (.mul (.mul e1 e3)
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) e4)) (.add
          (.mul (.mul (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero))))))))))))
          (.sub (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero)))))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))))) (.mul e1 e7)))
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) e0)) (.add
          (.mul (.mul (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero))))))))))))
          (.sub (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero)))))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))))) (.mul e1 e7)))
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) e0)) (.add
          (.mul (.mul (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero))))))))))))
          (.sub (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero)))))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))))) (.mul e1 e7)))
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) e0)) (.add
          (.mul (.mul (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero))))))))))))
          (.sub (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero)))))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))))) (.mul e1 e7)))
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) e0)) (.add (.mul (.mul e1
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))) (.mul (.add e7
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))) e5))
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.add (.mul (.mul e1
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))) (.mul (.add e7
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))) e5))
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.add (.mul (.mul e1
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))) (.mul (.sub e7
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))) e5))
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))) (.add (.mul (.mul e1
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))) (.mul (.sub e7
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))) e5))
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))) (.add (.mul
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) e0) (.mul .one .one)) (.mul (.mul (.mul (.mul e1 e5)
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.mul (.add
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ (.succ .zero))))))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))))))))))))))))) (.add (.mul (.add .one (.mul e1 e3))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))) (.add (.mul e1 e2) (.add (.mul (.mul e1 e5) e6) (.add .zero (.add .zero
          (.add .zero (.add .zero (.add .zero (.add .zero (.add .zero (.add .zero (.add .zero
          (.add (.mul (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero)))))))))))) e0)
          (.mul (.mul (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ (.succ .zero)))))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero)))))))))))) (.mul
          (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero)))))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero)))))))))))))) (.mul (.mul (.mul (.mul e1 e5)
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) .one)))))))))))))) rfl)))
    (fun (e : Equivalent d.abs d.neg) =>
      have p₂ : Le zero ((k.mul (g.mul g)).mul ((ν.sub (h.mul M)).mul (E.sub z))) :=
        mul_nonneg weight (mul_nonneg less (FiniteRatio.sub_nonneg_iff.mpr right))
      have p₃ : Le zero ((k.mul (g.mul g)).mul ((ν.add (h.mul M)).mul (E.sub x))) :=
        mul_nonneg weight (mul_nonneg more (FiniteRatio.sub_nonneg_iff.mpr left))
      (le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left hk rate) (add_le_add
          (le_of_equivalent (mul_congr (equivalent_refl (k.mul M)) e)) (add_le_add p₀ (add_le_add p₁
          (add_le_add p₁ (add_le_add p₁ (add_le_add p₁ (add_le_add p₂ (add_le_add p₂ (add_le_add p₃
          (add_le_add p₃ (add_le_add (le_of_equivalent unit₂) (le_of_equivalent (unit₁
          (((k.mul M).mul g).mul (z.sub x)))))))))))))))) (prove rationalRing rationalRingLaws
          (.cons y (.cons k (.cons X (.cons Λ (.cons y.abs (.cons M (.cons d.abs (.cons ν (.cons z
          (.cons x (.cons g (.cons E (.cons h (Variables.nil rationalRing))))))))))))))
          (.add (.add e0 (.mul e1 e2)) (.add (.mul e1 (.add (.add (.mul e3 e4) (.mul e5 e6))
          (.mul e7 (.mul (.add (.sub
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) e0)
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
          e0)) (.add (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero))))))))))))
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))))))) (.add (.mul (.mul e1 e5)
          (.neg (.mul (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero)))))))))))))) (.add (.mul (.mul e1 e3)
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) e4)) (.add
          (.mul (.mul (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero))))))))))))
          (.sub (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero)))))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))))) (.mul e1 e7)))
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) e0)) (.add
          (.mul (.mul (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero))))))))))))
          (.sub (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero)))))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))))) (.mul e1 e7)))
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) e0)) (.add
          (.mul (.mul (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero))))))))))))
          (.sub (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero)))))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))))) (.mul e1 e7)))
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) e0)) (.add
          (.mul (.mul (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero))))))))))))
          (.sub (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero)))))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))))) (.mul e1 e7)))
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) e0)) (.add (.mul (.mul e1
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))) (.mul (.sub e7
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))) e5))
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.add (.mul (.mul e1
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))) (.mul (.sub e7
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))) e5))
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.add (.mul (.mul e1
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))) (.mul (.add e7
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))) e5))
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))) (.add (.mul (.mul e1
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))) (.mul (.add e7
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))) e5))
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))) (.add (.mul
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) e0) (.mul .one .one)) (.mul (.mul (.mul (.mul e1 e5)
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) .one)))))))))))))) (.add (.mul (.add .one (.mul e1 e3))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))) (.add (.mul e1 e2) (.add (.mul (.mul e1 e5) e6) (.add .zero (.add .zero
          (.add .zero (.add .zero (.add .zero (.add .zero (.add .zero (.add .zero (.add .zero
          (.add (.mul (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero)))))))))))) e0)
          (.mul (.mul (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ (.succ .zero)))))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero)))))))))))) (.mul
          (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero)))))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero)))))))))))))) (.mul (.mul (.mul (.mul e1 e5)
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.mul (.add
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ (.succ .zero))))))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))))))))))))))))) rfl)))

/-- **One step between two levels.** If two levels differ by at most `E` at the three places, and
the difference `X` of two rates is bounded from above by the comparison at their jets, then the
difference of the levels at `j` plus `k X` is at most `(1 + k Λ) E`. -/
theorem gridJet_step_le {E X : FiniteRatio} {n : Nat} {j : Int} (hh : Lt zero h) (hk : Le zero k)
    (hΛ : Le zero Λ) (small : ∀ i, Le ((u n i).sub (v n i)).abs E)
    (rate : RateBelow h k Λ X (gridJet h u n j) (gridJet h v n j)) :
    Le (((u n j).sub (v n j)).add (k.mul X)) ((one.add (k.mul Λ)).mul E) :=
  let g := halfInv h
  let i := (j.sub Int.one)
  let l := (j.add Int.one)
  rate.elim (fun M e => e.elim (fun ν (c : And (Le zero M) (And (Le (h.mul M) ν)
      (And (Le (k.mul ν) (h.mul h)) (Le X (((Λ.mul ((u n j).sub (v n j)).abs).add (M.mul
          ((((u n l).sub (u n i)).mul g).sub (((v n l).sub (v n i)).mul g)).abs)).add (ν.mul
          (((((u n l).sub (u n j)).add ((u n i).sub (u n j))).mul ((g.mul g).add (g.mul g))).sub
          ((((v n l).sub (v n j)).add ((v n i).sub (v n j))).mul ((g.mul g).add (g.mul g))))))))))
          =>
    jet_step_le (x := ((u n i).sub (v n i))) (z := ((u n l).sub (v n l))) hk hΛ (halfInv_unit hh)
        c.left
      c.right.left hh.left c.right.right.left (le_of_abs_le (small i)) (small j)
      (le_of_abs_le (small l))
      (le_trans c.right.right.right (le_of_equivalent (add_congr (add_congr (equivalent_refl _)
          (mul_congr (equivalent_refl M) (FiniteRatio.abs_congr
            (prove rationalRing rationalRingLaws (.cons (u n l) (.cons (u n i) (.cons g (.cons
                (v n l) (.cons (v n i) (Variables.nil rationalRing)))))) (.sub (.mul (.sub e0 e1)
                e2) (.mul (.sub e3 e4) e2)) (.mul (.sub (.sub e0 e3) (.sub e1 e4)) e2) rfl))))
        (prove rationalRing rationalRingLaws (.cons ν (.cons (u n l) (.cons (u n j) (.cons (u n i)
            (.cons g (.cons (v n l) (.cons (v n j) (.cons (v n i) (Variables.nil
            rationalRing))))))))) (.mul e0 (.sub (.mul (.add (.sub e1 e2) (.sub e3 e2))
            (.add (.mul e4 e4) (.mul e4 e4))) (.mul (.add (.sub e5 e6) (.sub e7 e6)) (.add (.mul e4
            e4) (.mul e4 e4))))) (.mul e0 (.mul (.add (.sub (.sub e1 e5) (.sub e2 e6))
            (.sub (.sub e3 e7) (.sub e2 e6))) (.add (.mul e4 e4) (.mul e4 e4)))) rfl))))))

/-- If two levels differ by at most `E`, the first coefficients of their jets differ by at most
`E / h`. -/
theorem gridJet_slope_le {E : FiniteRatio} {n : Nat} (hh : Lt zero h)
    (small : ∀ i, Le ((u n i).sub (v n i)).abs E) (j : Int) :
    Le (h.mul ((gridJet h u n j).j1.sub (gridJet h v n j).j1).abs) E :=
  let g := halfInv h
  let i := (j.sub Int.one)
  let l := (j.add Int.one)
  let x := ((((u n l).sub (u n i)).mul g).sub (((v n l).sub (v n i)).mul g))
  have bound : Le (((u n l).sub (v n l)).sub ((u n i).sub (v n i))).abs (E.add E) := abs_sub_le
      (small l) (small i)
  le_trans (le_of_equivalent (equivalent_symm (FiniteRatio.abs_mul_of_nonneg_left hh.left x)))
    (abs_le_of_add_self (abs_le_congr
      (eqv_of_certificate (equivalent_symm (mul_congr (equivalent_refl (((u n l).sub (v n l)).sub
          ((u n i).sub (v n i)))) (halfInv_unit hh))) (prove rationalRing rationalRingLaws (.cons
          (u n l) (.cons (v n l) (.cons (u n i) (.cons (v n i) (.cons h (.cons g (Variables.nil
          rationalRing))))))) (.add (.sub (.sub e0 e1) (.sub e2 e3)) (.mul (.sub (.sub e0 e1)
          (.sub e2 e3)) (.mul (.add e4 e4) e5))) (.add (.add (.mul e4 (.sub (.mul (.sub e0 e2) e5)
          (.mul (.sub e1 e3) e5))) (.mul e4 (.sub (.mul (.sub e0 e2) e5) (.mul (.sub e1 e3) e5))))
          (.mul (.sub (.sub e0 e1) (.sub e2 e3)) .one)) rfl)) bound))

end Omega.GridScheme
