/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Wave.Bound

/-!
Omega original.

The scheme of the wave equation with equal steps preserves order: larger initial values, larger
initial velocities and larger sources give a larger solution. A sequence in time with large enough
second differences therefore bounds a solution, also when the source depends on the solution.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)

variable {e s g t : Nat → Int → FiniteRatio}

/-- **Positivity.** If the two outer initial values, the initial motions and the sources in the
backward cone of `(n + 1, j)` are nonnegative, the value `e(n + 1, j)` is nonnegative. -/
theorem wave_nonneg {n : Nat} {j : Int}
    (h : ∀ m, Nat.lt m n → ∀ i, WaveStep rationalRing e s m i)
    (right : Le zero (e Nat.zero ((j.add (Int.ofNat n.succ)))))
    (left : Le zero (e Nat.zero ((j.sub (Int.ofNat n.succ)))))
    (motion : ∀ k, Nat.lt k n.succ → Le zero (initialMotion e (conePlace j n.succ k)))
    (hs : ∀ l, Nat.lt l n → ∀ k, Nat.lt k l.succ →
      Le zero (s (n.sub l) (conePlace j l.succ k))) : Le zero (e n.succ j) :=
  have sources : Le zero (sum (fun l => row rationalRing (s (n.sub l)) j l.succ) n) :=
    sum_nonneg (fun l hl => sum_nonneg (f := fun k => s (n.sub l) (conePlace j l.succ k)) (hs l hl))
  have velocities : Le zero (row rationalRing (doubledVelocity rationalRing e) j n.succ) :=
    sum_nonneg (f := fun k => doubledVelocity rationalRing e (conePlace j n.succ k))
      (fun k hk => le_congr (equivalent_refl zero)
        (equivalent_symm (doubledVelocity_eq e (conePlace j n.succ k)))
        (add_nonneg (motion k hk) (motion k hk)))
  le_of_add_self_le (le_congr (equivalent_symm (rationalRingLaws.add_zero zero))
    (equivalent_symm (dAlembert_formula rationalRingLaws n h j))
    (add_nonneg (add_nonneg (add_nonneg right left) velocities) (add_nonneg sources sources)))

/-- The difference of two solutions solves the scheme with the difference of the sources. -/
theorem WaveStep.sub {n : Nat} {i : Int} (k : WaveStep rationalRing g t n i)
    (h : WaveStep rationalRing e s n i) :
    WaveStep rationalRing (fun n i => (g n i).sub (e n i)) (fun n i => (t n i).sub (s n i)) n i :=
  eqv_of_certificate (add_congr k (equivalent_symm h)) (prove rationalRing rationalRingLaws (.cons
      (g n.succ.succ i) (.cons (e n.succ.succ i) (.cons (g n.succ (i.add Int.one)) (.cons (g n.succ
      (i.sub Int.one)) (.cons (g n i) (.cons (t n.succ i) (.cons (e n.succ (i.add Int.one)) (.cons
      (e n.succ (i.sub Int.one)) (.cons (e n i) (.cons (s n.succ i) (Variables.nil
      rationalRing))))))))))) (.add (.sub e0 e1) (.add (.add (.sub (.add e2 e3) e4) e5) e1))
      (.add (.add (.sub (.add (.sub e2 e6) (.sub e3 e7)) (.sub e4
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) (.sub e5
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
      (.add e0 (.add (.sub (.add e6 e7)
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))) rfl)

/-- The negative of a solution solves the scheme with the negative source. -/
theorem WaveStep.neg {n : Nat} {i : Int} (h : WaveStep rationalRing e s n i) :
    WaveStep rationalRing (fun n i => (e n i).neg) (fun n i => (s n i).neg) n i :=
  eqv_of_certificate (equivalent_symm h) (prove rationalRing rationalRingLaws (.cons (e n.succ.succ
      i) (.cons (e n.succ (i.add Int.one)) (.cons (e n.succ (i.sub Int.one)) (.cons (e n i) (.cons
      (s n.succ i) (Variables.nil rationalRing)))))) (.add (.neg e0) e0)
      (.add (.add (.sub (.add (.neg e1) (.neg e2)) (.neg e3)) (.neg e4)) (.add (.sub (.add e1 e2)
      e3) e4)) rfl)

/-- The initial motion of a difference is the difference of the initial motions. -/
theorem initialMotion_sub (i : Int) :
    Equivalent (initialMotion (fun n i => (g n i).sub (e n i)) i)
      ((initialMotion g i).sub (initialMotion e i)) :=
  prove rationalRing rationalRingLaws (.cons (g Nat.one i) (.cons (e Nat.one i) (.cons (g Nat.zero
      (i.add Int.one)) (.cons (e Nat.zero (i.add Int.one)) (.cons (g Nat.zero (i.sub Int.one))
      (.cons (e Nat.zero (i.sub Int.one)) (.cons oneHalf (Variables.nil rationalRing))))))))
      (.sub (.sub e0 e1) (.mul (.add (.sub e2 e3) (.sub e4 e5)) e6)) (.sub (.sub e0 (.mul (.add e2
      e4) e6)) (.sub e1 (.mul (.add e3 e5) e6))) rfl

/-- The initial motion of the negative is the negative of the initial motion. -/
theorem initialMotion_neg (i : Int) :
    Equivalent (initialMotion (fun n i => (e n i).neg) i) (initialMotion e i).neg :=
  prove rationalRing rationalRingLaws (.cons (e Nat.one i) (.cons (e Nat.zero (i.add Int.one))
      (.cons (e Nat.zero (i.sub Int.one)) (.cons oneHalf (Variables.nil rationalRing)))))
      (.sub (.neg e0) (.mul (.add (.neg e1) (.neg e2)) e3)) (.neg (.sub e0 (.mul (.add e1 e2) e3)))
      rfl

/-- **Monotonicity.** If one solution has smaller initial values, smaller initial motions and
smaller sources than another, it is smaller at every time up to `n + 1`. -/
theorem wave_mono {n : Nat}
    (h : ∀ m, Nat.lt m n → ∀ i, WaveStep rationalRing e s m i)
    (k : ∀ m, Nat.lt m n → ∀ i, WaveStep rationalRing g t m i)
    (start : ∀ i, Le (e Nat.zero i) (g Nat.zero i))
    (motion : ∀ i, Le (initialMotion e i) (initialMotion g i))
    (source : ∀ m, Nat.lt m n → ∀ i, Le (s m.succ i) (t m.succ i)) (j : Int) :
    Le (e n.succ j) (g n.succ j) :=
  have gap {x y : FiniteRatio} (p : Le x y) : Le zero (y.sub x) := FiniteRatio.sub_nonneg_iff.mpr p
  FiniteRatio.sub_nonneg_iff.mp (wave_nonneg (e := fun n i => (g n i).sub (e n i))
    (fun m hm i => (k m hm i).sub (h m hm i)) (gap (start _)) (gap (start _))
    (fun _ _ => le_congr (equivalent_refl zero) (equivalent_symm (initialMotion_sub _))
      (gap (motion _)))
    (fun _ hl _ _ => gap (at_earlier_time
      (P := fun m => ∀ i, Le (s m i) (t m i)) source hl _)))

/-- If `|e(0, i)| ≤ g(0, i)` and the absolute values of the initial motions and of the sources of
`e` are at most the initial motions and the sources of `g`, then `|e| ≤ g` at the time `n + 1`. -/
theorem wave_abs_le {n : Nat}
    (h : ∀ m, Nat.lt m n → ∀ i, WaveStep rationalRing e s m i)
    (k : ∀ m, Nat.lt m n → ∀ i, WaveStep rationalRing g t m i)
    (start : ∀ i, Le (e Nat.zero i).abs (g Nat.zero i))
    (motion : ∀ i, Le (initialMotion e i).abs (initialMotion g i))
    (source : ∀ m, Nat.lt m n → ∀ i, Le (s m.succ i).abs (t m.succ i)) (j : Int) :
    Le (e n.succ j).abs (g n.succ j) :=
  abs_le
    (wave_mono h k (fun i => le_of_abs_le (start i)) (fun i => le_of_abs_le (motion i))
      (fun m hm i => le_of_abs_le (source m hm i)) j)
    (wave_mono (fun m hm i => (h m hm i).neg) k (fun i => neg_le_of_abs_le (start i))
      (fun i => le_congr (equivalent_symm (initialMotion_neg i)) (equivalent_refl _)
        (neg_le_of_abs_le (motion i)))
      (fun m hm i => neg_le_of_abs_le (source m hm i)) j)

/-- The second difference `G(m + 1) - 2 G(m) + G(m - 1)` of a sequence in time. -/
def timeCurvature (G : Nat → FiniteRatio) (m : Nat) : FiniteRatio :=
  (((G m.succ).sub ((G m).add (G m))).add (G m.pred))

/-- A sequence in time solves the scheme with its second difference as the source. -/
theorem timeCurvature_step (G : Nat → FiniteRatio) (n : Nat) (i : Int) :
    WaveStep rationalRing (fun n _ => G n) (fun n _ => timeCurvature G n) n i :=
  prove rationalRing rationalRingLaws (.cons (G n.succ.succ) (.cons (G n.succ) (.cons (G n)
      (Variables.nil rationalRing)))) e0 (.add (.sub (.add e1 e1) e2) (.add (.sub e0 (.add e1 e1))
      e2)) rfl

/-- **Comparison with a sequence in time.** Let `G(0)` bound the initial values and `G(1) - G(0)`
the initial motions. Suppose that as long as `G` bounds the solution up to the time `m + 1`, its
second difference at `m + 1` bounds the source at `m + 1`. Then `|e(n, j)| ≤ G(n)` at all times up
to `N + 1`. The source may depend on the solution. -/
theorem wave_comparison {N : Nat} {G : Nat → FiniteRatio}
    (h : ∀ m, Nat.lt m N → ∀ i, WaveStep rationalRing e s m i)
    (start : ∀ i, Le (e Nat.zero i).abs (G Nat.zero))
    (motion : ∀ i, Le (initialMotion e i).abs ((G Nat.one).sub (G Nat.zero)))
    (source : ∀ m, Nat.lt m N → (∀ k, Nat.le k m.succ → ∀ i, Le (e k i).abs (G k)) →
      ∀ i, Le (s m.succ i).abs (timeCurvature G m.succ)) :
    ∀ n, Nat.le n N.succ → ∀ j, Le (e n j).abs (G n) :=
  have slope (i : Int) : Equivalent ((G Nat.one).sub (G Nat.zero)) (initialMotion (fun n _ => G n)
      i) :=
    eqv_of_certificate (FiniteRatio.mul_congr (equivalent_refl (G Nat.zero)) oneHalf_add) (prove
        rationalRing rationalRingLaws (.cons (G Nat.one) (.cons (G Nat.zero) (.cons oneHalf
        (Variables.nil rationalRing)))) (.add (.sub e0 e1) (.mul e1 .one)) (.add (.sub e0
        (.mul (.add e1 e1) e2)) (.mul e1 (.add e2 e2))) rfl)
  have all : ∀ n, Nat.le n N.succ → ∀ k, Nat.le k n → ∀ j, Le (e k j).abs (G k) := fun n =>
    Nat.rec (motive := fun n => Nat.le n N.succ → ∀ k, Nat.le k n → ∀ j, Le (e k j).abs (G k))
      (fun _ _ hk j => Eq.subst (motive := fun k => Le (e k j).abs (G k))
        (Nat.eq_zero_of_le_zero hk).symm (start j))
      (fun n ih hn k hk j => (Nat.lt_or_eq_of_le hk).elim
        (fun l => ih (Nat.le_of_succ_le hn) k (Nat.le_of_lt_succ l) j)
        (fun q => Eq.subst (motive := fun k => Le (e k j).abs (G k)) q.symm
          (have hN : ∀ m, Nat.lt m n → Nat.lt m N := fun _ hm =>
            Nat.lt_of_lt_of_le hm (Nat.le_of_succ_le_succ hn)
          wave_abs_le (g := fun n _ => G n) (t := fun n _ => timeCurvature G n)
            (fun m hm i => h m (hN m hm) i) (fun m _ i => timeCurvature_step G m i) start
            (fun i => le_congr (equivalent_refl _) (slope i) (motion i))
            (fun m hm i => source m (hN m hm)
              (fun k hk => ih (Nat.le_of_succ_le hn) k (Nat.le_trans hk hm)) i) j))) n
  fun n hn => all n hn n (Nat.le_refl n)

end Omega.GridScheme
