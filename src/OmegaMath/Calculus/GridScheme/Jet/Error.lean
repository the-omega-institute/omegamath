/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Data.FiniteRatio.NatDiv
public import OmegaMath.Calculus.GridScheme.Jet.Scheme

/-!
Omega original.

The error of the jet scheme `u(n + 1, j) = u(n, j) + k F(a)`. If the differences of the rates at the
jets of the computed and of the exact values satisfy the comparison of `RateBelow`, the error at
the time `n` is at most the sequence with `Y(0) = m` and `Y(n + 1) = (1 + k Λ) Y(n) + k τ`. The
comparison is needed only at jets whose distance is allowed by the bound itself.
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

/-! ### The error -/

/-- The sequence with `Y(0) = m` and `Y(n + 1) = q Y(n) + s`. -/
def stepMajorant (q s m : FiniteRatio) (n : Nat) : FiniteRatio :=
  Nat.rec (motive := fun _ => FiniteRatio) m (fun _ y => ((q.mul y).add s)) n

/-- The sequence depends only on the value of `s`. -/
theorem stepMajorant_congr {s t : FiniteRatio} (e : Equivalent s t) (q m : FiniteRatio) (n : Nat) :
    Equivalent (stepMajorant q s m n) (stepMajorant q t m n) :=
  Nat.rec (motive := fun n => Equivalent (stepMajorant q s m n) (stepMajorant q t m n))
    (equivalent_refl m) (fun _ ih => add_congr (mul_congr (equivalent_refl q) ih) e) n

/-- **Error of the rounded jet scheme.** Let `u` satisfy the scheme with the rate `F` up to the
rounding error `k ε`, let `v` satisfy it up to `k τ`, and let `|u - v| ≤ m` at time zero. Let
`Λ ≥ 0`, and let `Y` be the sequence with `Y(0) = m` and `Y(n + 1) = (1 + k Λ) Y(n) + k (τ + ε)`.
Suppose that at every time `l < n` at which the error is at most `Y(l)`, the rates at the jets of
`u` and of `v` satisfy the comparison with `Λ` in both directions. Then `|u - v| ≤ Y(n)` at the time
`n`. -/
theorem jet_error_rounded {ε : FiniteRatio} {n : Nat} (hh : Lt zero h) (hk : Le zero k)
    (hΛ : Le zero Λ) (rounded : ∀ l, Nat.lt l n → ∀ i, JetResidual h k ε F u l i)
    (residual : ∀ l, Nat.lt l n → ∀ i, JetResidual h k τ F v l i)
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs m)
    (near : ∀ l, Nat.lt l n →
      (∀ i, Le ((u l i).sub (v l i)).abs (stepMajorant (one.add (k.mul Λ)) (k.mul (τ.add ε)) m l)) →
          ∀ i,
      And (RateBelow h k Λ ((F l i (gridJet h u l i)).sub (F l i (gridJet h v l i)))
          (gridJet h u l i) (gridJet h v l i))
        (RateBelow h k Λ ((F l i (gridJet h v l i)).sub (F l i (gridJet h u l i)))
          (gridJet h v l i) (gridJet h u l i))) :
    ∀ j, Le ((u n j).sub (v n j)).abs (stepMajorant (one.add (k.mul Λ)) (k.mul (τ.add ε)) m n) :=
  let Y := stepMajorant (one.add (k.mul Λ)) (k.mul (τ.add ε)) m
  have all : ∀ l, Nat.le l n → ∀ j, Le ((u l j).sub (v l j)).abs (Y l) := fun l =>
    Nat.rec (motive := fun l => Nat.le l n → ∀ j, Le ((u l j).sub (v l j)).abs (Y l))
      (fun _ => start)
      (fun l ih hl j =>
        have before := ih (Nat.le_of_succ_le hl)
        have after (i : Int) : Le ((v l i).sub (u l i)).abs (Y l) :=
          le_trans (le_of_equivalent (FiniteRatio.abs_sub_comm (v l i) (u l i))) (before i)
        have rates := near l hl before j
        let f := F l j (gridJet h u l j)
        let g := F l j (gridJet h v l j)
        have up : Le (((u l j).sub (v l j)).add (k.mul (f.sub g))) ((one.add (k.mul Λ)).mul (Y l))
            :=
          gridJet_step_le hh hk hΛ before rates.left
        have down : Le (((v l j).sub (u l j)).add (k.mul (g.sub f))) ((one.add (k.mul Λ)).mul (Y l))
            :=
          gridJet_step_le hh hk hΛ after rates.right
        abs_le
          (le_of_certificate (add_le_add up (add_le_add (le_of_abs_le (rounded l hl j))
              (neg_le_of_abs_le (residual l hl j)))) (prove rationalRing rationalRingLaws (.cons
              (u l.succ j) (.cons (v l.succ j) (.cons k (.cons Λ (.cons (Y l) (.cons ε (.cons τ
              (.cons (u l j) (.cons (v l j) (.cons f (.cons g (Variables.nil
              rationalRing)))))))))))) (.add (.sub e0 e1) (.add (.mul (.add .one (.mul e2 e3)) e4)
              (.add (.mul e2 e5) (.mul e2 e6)))) (.add (.add (.mul (.add .one (.mul e2 e3)) e4)
              (.mul e2 (.add e6 e5))) (.add (.add (.sub e7
              (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) (.mul e2
              (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
              .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
              (.succ .zero)))))))))))))) (.add (.sub e0 (.add e7 (.mul e2
              (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
              .zero))))))))))))) (.neg (.sub e1
              (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
              (.mul e2 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
              .zero)))))))))))))))))) rfl))
          (le_of_certificate (add_le_add down (add_le_add (neg_le_of_abs_le (rounded l hl j))
              (le_of_abs_le (residual l hl j)))) (prove rationalRing rationalRingLaws (.cons
              (u l.succ j) (.cons (v l.succ j) (.cons k (.cons Λ (.cons (Y l) (.cons ε (.cons τ
              (.cons (v l j) (.cons (u l j) (.cons g (.cons f (Variables.nil
              rationalRing)))))))))))) (.add (.neg (.sub e0 e1)) (.add (.mul (.add .one (.mul e2
              e3)) e4) (.add (.mul e2 e5) (.mul e2 e6)))) (.add (.add (.mul (.add .one (.mul e2 e3))
              e4) (.mul e2 (.add e6 e5))) (.add (.add (.sub e7
              (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) (.mul e2
              (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
              .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
              (.succ .zero)))))))))))))) (.add (.neg (.sub e0
              (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
              (.mul e2 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
              .zero))))))))))))))) (.sub e1 (.add e7 (.mul e2
              (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
              .zero)))))))))))))))) rfl))) l
  all n (Nat.le_refl n)

/-- **Error of the jet scheme.** Let `u` solve the scheme with the rate `F`, let `v` satisfy it up
to `k τ`, and let `|u - v| ≤ m` at time zero. Let `Λ ≥ 0`, and let `Y` be the sequence with
`Y(0) = m` and `Y(n + 1) = (1 + k Λ) Y(n) + k τ`. Suppose that at every time `l < n` at which the
error is at most `Y(l)`, the rates at the jets of `u` and of `v` satisfy the comparison with `Λ` in
both directions. Then `|u - v| ≤ Y(n)` at the time `n`. -/
theorem jet_error {n : Nat} (hh : Lt zero h) (hk : Le zero k) (hΛ : Le zero Λ)
    (scheme : ∀ l, Nat.lt l n → ∀ i, JetStep h k F u l i)
    (residual : ∀ l, Nat.lt l n → ∀ i, JetResidual h k τ F v l i)
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs m)
    (near : ∀ l, Nat.lt l n →
      (∀ i, Le ((u l i).sub (v l i)).abs (stepMajorant (one.add (k.mul Λ)) (k.mul τ) m l)) → ∀ i,
      And (RateBelow h k Λ ((F l i (gridJet h u l i)).sub (F l i (gridJet h v l i)))
          (gridJet h u l i) (gridJet h v l i))
        (RateBelow h k Λ ((F l i (gridJet h v l i)).sub (F l i (gridJet h u l i)))
          (gridJet h v l i) (gridJet h u l i))) :
    ∀ j, Le ((u n j).sub (v n j)).abs (stepMajorant (one.add (k.mul Λ)) (k.mul τ) m n) := fun j =>
  have same (l : Nat) : Le (stepMajorant (one.add (k.mul Λ)) (k.mul (τ.add zero)) m l)
      (stepMajorant (one.add (k.mul Λ)) (k.mul τ) m l) :=
    le_of_equivalent (stepMajorant_congr (prove rationalRing rationalRingLaws (.cons k (.cons τ
        (Variables.nil rationalRing))) (.mul e0 (.add e1 .zero)) (.mul e0 e1) rfl) _ m l)
  le_trans (jet_error_rounded hh hk hΛ (fun l hl i => (scheme l hl i).residual) residual start
    (fun l hl small => near l hl (fun i => le_trans (small i) (same l))) j) (same n)

/-- For `Λ = 0` the bound of the error is `m + n s`. -/
theorem stepMajorant_zero (k s m : FiniteRatio) (n : Nat) :
    Equivalent (stepMajorant (one.add (k.mul zero)) s m n) (m.add ((ofNat n).mul s)) :=
  let Y := stepMajorant (one.add (k.mul zero)) s m
  Nat.rec (motive := fun n => Equivalent (Y n) (m.add ((ofNat n).mul s)))
    (prove rationalRing rationalRingLaws (.cons m (.cons s (Variables.nil rationalRing))) e0
        (.add e0 (.mul .zero e1)) rfl)
    (fun n ih => eqv_of_certificate (add_congr ih (equivalent_symm (mul_congr (ofNat_succ n)
        (equivalent_refl s)))) (prove rationalRing rationalRingLaws (.cons k (.cons (Y n) (.cons s
        (.cons m (.cons (ofNat n) (.cons (ofNat n.succ) (Variables.nil rationalRing)))))))
        (.add (.add (.mul (.add .one (.mul e0 .zero)) e1) e2) (.add (.add e3 (.mul e4 e2)) (.mul e5
        e2))) (.add (.add e3 (.mul e5 e2)) (.add e1 (.mul (.add e4 .one) e2))) rfl)) n

/-- For `q ≥ 1` and `s ≥ 0` the bound of the error is at most `q ^ n (m + n s)`. -/
theorem stepMajorant_le {q s : FiniteRatio} (hq : Le one q) (hs : Le zero s)
    (n : Nat) : Le (stepMajorant q s m n) ((pow q n).mul (m.add ((ofNat n).mul s))) :=
  let Y := stepMajorant q s m
  have hq₀ : Le zero q := le_trans FiniteRatio.zero_le_one hq
  have large : ∀ n : Nat, Le one (pow q n) := fun n =>
    Nat.rec (motive := fun n => Le one (pow q n)) (le_refl one)
      (fun n ih => le_of_certificate (add_le_add (mul_nonneg (FiniteRatio.sub_nonneg_iff.mpr ih)
          hq₀) (add_le_add hq (le_of_equivalent (equivalent_refl (pow q n.succ))))) (prove
          rationalRing rationalRingLaws (.cons (pow q n) (.cons q (.cons (pow q n.succ)
          (Variables.nil rationalRing)))) (.add .one (.add (.mul (.sub e0 .one) e1) (.add e1 e2)))
          (.add e2 (.add .zero (.add .one (.mul e0 e1)))) rfl)) n
  Nat.rec (motive := fun n => Le (Y n) ((pow q n).mul (m.add ((ofNat n).mul s))))
    (le_of_equivalent (prove rationalRing rationalRingLaws (.cons m (.cons s (Variables.nil
        rationalRing))) e0 (.mul .one (.add e0 (.mul .zero e1))) rfl))
    (fun n ih => le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left hq₀ ih) (add_le_add
        (mul_le_mul_of_nonneg_right hs (large n.succ)) (add_le_add (le_of_equivalent
        (equivalent_refl ((pow q n.succ).mul (m.add ((ofNat n).mul s))))) (ge_of_equivalent
        (mul_congr (equivalent_refl (pow q n.succ)) (mul_congr (ofNat_succ n) (equivalent_refl
        s))))))) (prove rationalRing rationalRingLaws (.cons q (.cons (Y n) (.cons s (.cons (pow q
        n) (.cons m (.cons (ofNat n) (.cons (pow q n.succ) (.cons (ofNat n.succ) (Variables.nil
        rationalRing))))))))) (.add (.add (.mul e0 e1) e2) (.add (.mul e0 (.mul e3 (.add e4 (.mul e5
        e2)))) (.add (.mul e6 e2) (.add (.mul e6 (.add e4 (.mul e5 e2))) (.mul e6 (.mul e7 e2))))))
        (.add (.mul e6 (.add e4 (.mul e7 e2))) (.add (.mul e0 e1) (.add (.mul .one e2)
        (.add (.mul (.mul e3 e0) (.add e4 (.mul e5 e2))) (.mul e6 (.mul (.add e5 .one) e2))))))
        rfl)) n

end Omega.GridScheme
