/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Basic
public import OmegaInit.Data.Int.Lemmas
public import OmegaMath.Calculus.GridScheme.Wave.Cone

/-!
Omega original.

The leapfrog scheme of the wave equation with any ratio of the steps, and its discrete energy, over
any commutative ring. Let `ρ` be the square of time step over place step. The energy of two
neighbouring levels changes from one time to the next only by the flux through the ends of the
interval. On a periodic grid and on an interval with fixed ends it is therefore kept.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)

variable {A : Type} {relation : A → A → Prop}

/-- The equation of the scheme for `u_tt = u_xx` with centre `(n + 1, j)`. Here `ρ` is the square of
the time step divided by the place step, and the second difference in time is `ρ` times the second
difference in place. -/
def RatioStep (r : CommRingOps A relation) (ρ : A) (u : Nat → Int → A) (n : Nat) (j : Int) :
    Prop :=
  r.eqv (r.add (u n.succ.succ j) (u n j))
    (r.add (r.add (u n.succ j) (u n.succ j)) (r.mul ρ (r.sub (r.add (u n.succ (j.add Int.one))
        (u n.succ (j.sub Int.one))) (r.add (u n.succ j) (u n.succ j)))))

/-- The energy at the place `j` of the levels `n` and `n + 1`: the square of the difference in time
plus `ρ` times the product of the differences in place at the two times. -/
def energyDensity (r : CommRingOps A relation) (ρ : A) (u : Nat → Int → A) (n : Nat) (j : Int) :
    A :=
  (r.add (r.mul (r.sub (u n.succ j) (u n j)) (r.sub (u n.succ j) (u n j))) (r.mul ρ (r.mul (r.sub
      (u n.succ (j.add Int.one)) (u n.succ j)) (r.sub (u n (j.add Int.one)) (u n j)))))

/-- The flux of energy through the left end of the cell of `j` from the time `n` to `n + 1`. -/
def energyFlux (r : CommRingOps A relation) (ρ : A) (u : Nat → Int → A) (n : Nat) (j : Int) : A :=
  (r.mul ρ (r.mul (r.sub (u n.succ j) (u n.succ (j.sub Int.one))) (r.sub (u n.succ.succ j)
      (u n j))))

/-- The sum of a function over the places `0, 1, ..., N - 1`. -/
def placeSum (r : CommRingOps A relation) (f : Int → A) (N : Nat) : A :=
  sumRange r.zero r.add (fun j => f (Int.ofNat j)) N

/-- The energy of the levels `n` and `n + 1` on the places `0, 1, ..., N - 1`. -/
def energy (r : CommRingOps A relation) (ρ : A) (u : Nat → Int → A) (N n : Nat) : A :=
  placeSum r (energyDensity r ρ u n) N

/-- The function takes the same values at places with the distance `N`. -/
def Periodic (r : CommRingOps A relation) (N : Nat) (f : Int → A) : Prop :=
  ∀ j, r.eqv (f ((j.add (Int.ofNat N)))) (f j)

section Ring

variable {r : CommRingOps A relation} (law : r.Laws)
include law

/-- For equal steps the scheme with a ratio is the scheme of the wave equation without source. -/
theorem ratioStep_one (u : Nat → Int → A) (n : Nat) (j : Int) :
    Iff (RatioStep r r.one u n j) (WaveStep r u (fun _ _ => r.zero) n j) :=
  Iff.intro
    (fun h => eqv_of_sum law h (prove r law (.cons (u n.succ.succ j) (.cons (u n.succ j) (.cons
        (u n.succ (j.add Int.one)) (.cons (u n.succ (j.sub Int.one)) (.cons (u n j) (Variables.nil
        r)))))) (.add e0 (.add (.add e1 e1) (.mul .one (.sub (.add e2 e3) (.add e1 e1)))))
        (.add (.add (.sub (.add e2 e3) e4) .zero) (.add e0 e4)) rfl))
    (fun h => eqv_of_sum law h (prove r law (.cons (u n.succ.succ j) (.cons (u n j) (.cons (u n.succ
        (j.add Int.one)) (.cons (u n.succ (j.sub Int.one)) (.cons (u n.succ j) (Variables.nil
        r)))))) (.add (.add e0 e1) (.add (.sub (.add e2 e3) e1) .zero)) (.add (.add (.add e4 e4)
        (.mul .one (.sub (.add e2 e3) (.add e4 e4)))) e0) rfl))

/-- The sum over shifted places is the sum without the first and with one further term. -/
theorem placeSum_shift (f : Int → A) (N : Nat) :
    r.eqv (r.add (placeSum r (fun j => f ((j.add Int.one))) N) (f (Int.zero)))
      (r.add (placeSum r f N) (f (Int.ofNat N))) :=
  let S := placeSum r f
  let S' := placeSum r (fun j => f ((j.add Int.one)))
  Nat.rec (motive := fun N => r.eqv (r.add (S' N) (f (Int.zero))) (r.add (S N) (f (Int.ofNat N))))
    (law.refl _)
    (fun N ih =>
      eqv_of_sum law ih (prove r law (.cons (S' N) (.cons (f (Int.ofNat N.succ)) (.cons
          (f (Int.zero)) (.cons (S N) (.cons (f (Int.ofNat N)) (Variables.nil r))))))
          (.add (.add (.add e0 e1) e2) (.add e3 e4)) (.add (.add (.add e3 e4) e1) (.add e0 e2))
          rfl)) N

/-- The change of the energy at one place is the difference of the fluxes through its two ends. -/
theorem energyDensity_step {ρ : A} {u : Nat → Int → A} {n : Nat} {j : Int}
    (h : RatioStep r ρ u n j) :
    r.eqv (r.add (energyDensity r ρ u n.succ j) (energyFlux r ρ u n j))
      (r.add (energyDensity r ρ u n j) (energyFlux r ρ u n (j.add Int.one))) :=
  let a := u n j
  let b := u n.succ j
  let c := u n.succ.succ j
  let a' := u n (j.add Int.one)
  let b' := u n.succ (j.add Int.one)
  let c' := u n.succ.succ (j.add Int.one)
  let b₁ := u n.succ (j.sub Int.one)
  let b₂ := u n.succ (((j.add Int.one).sub Int.one))
  have back : r.eqv b₂ b := same_place law (u n.succ) (prove intRing intRingLaws (.cons j
      (Variables.nil intRing)) (.sub (.add e0 .one) .one) e0 rfl)
  (eqv_of_sum law (law.add_congr (law.mul_congr (law.refl ((r.sub c a))) h) (law.mul_congr back
      (law.refl ((r.mul ρ (r.sub c' a')))))) (prove r law (.cons c (.cons b (.cons ρ (.cons c'
      (.cons b' (.cons b₁ (.cons a (.cons a' (.cons b₂ (Variables.nil r))))))))))
      (.add (.add (.add (.mul (.sub e0 e1) (.sub e0 e1)) (.mul e2 (.mul (.sub e3 e0) (.sub e4 e1))))
      (.mul e2 (.mul (.sub e1 e5) (.sub e0 e6)))) (.add (.mul (.sub e0 e6) (.add (.add e1 e1)
      (.mul e2 (.sub (.add e4 e5) (.add e1 e1))))) (.mul e1 (.mul e2 (.sub e3 e7)))))
      (.add (.add (.add (.mul (.sub e1 e6) (.sub e1 e6)) (.mul e2 (.mul (.sub e4 e1) (.sub e7 e6))))
      (.mul e2 (.mul (.sub e4 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero)))))))))) (.sub e3 e7)))) (.add (.mul (.sub e0 e6) (.add e0 e6))
      (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.mul e2
      (.sub e3 e7))))) rfl))

/-- **Balance of energy.** Over the places `0, 1, ..., N - 1` the energy changes in one step by the
flux through the two ends, whatever the values at the ends are. -/
theorem energy_balance {ρ : A} {u : Nat → Int → A} {N n : Nat}
    (h : ∀ j, RatioStep r ρ u n j) :
    r.eqv (r.add (energy r ρ u N n.succ) (energyFlux r ρ u n (Int.zero)))
      (r.add (energy r ρ u N n) (energyFlux r ρ u n (Int.ofNat N))) :=
  let D := energyDensity r ρ u
  let F := energyFlux r ρ u n
  let F' := fun (j : Int) => F (j.add Int.one)
  have total : r.eqv (r.add (placeSum r (D n.succ) N) (placeSum r F N))
      (r.add (placeSum r (D n) N) (placeSum r F' N)) :=
    law.trans (law.symm (RangeRing.sum_add r law _ _ N))
      (law.trans (RangeRing.sum_congr r law _ _ (fun j => energyDensity_step law (h (Int.ofNat j)))
          N)
        (RangeRing.sum_add r law _ _ N))
  (eqv_of_sum law (law.add_congr total (placeSum_shift law F N)) (prove r law (.cons (placeSum r
      (D n.succ) N) (.cons (F (Int.zero)) (.cons (placeSum r (D n) N) (.cons (placeSum r F' N)
      (.cons (placeSum r F N) (.cons (F (Int.ofNat N)) (Variables.nil r))))))) (.add (.add e0 e1)
      (.add (.add e2 e3) (.add e4 e5))) (.add (.add e2 e5) (.add (.add e0 e4) (.add e3 e1))) rfl))

/-! ### Periodic grids -/

/-- If the initial levels have the period `N`, all levels have it. -/
theorem periodic_levels {ρ : A} {u : Nat → Int → A} {N : Nat}
    (h : ∀ n j, RatioStep r ρ u n j) (zero : Periodic r N (u Nat.zero))
    (one : Periodic r N (u Nat.one)) (n : Nat) : Periodic r N (u n) :=
  let p := Int.ofNat N
  (Nat.rec (motive := fun n => And (Periodic r N (u n)) (Periodic r N (u n.succ)))
    (And.intro zero one)
    (fun n ih => And.intro ih.right (fun j =>
      have right : r.eqv (u n.succ (((j.add p).add Int.one))) (u n.succ ((j.add Int.one))) :=
        law.trans (same_place law (u n.succ) (prove intRing intRingLaws (.cons j (.cons p
            (Variables.nil intRing))) (.add (.add e0 e1) .one) (.add (.add e0 .one) e1) rfl))
            (ih.right (j.add Int.one))
      have left : r.eqv (u n.succ (((j.add p).sub Int.one))) (u n.succ ((j.sub Int.one))) :=
        law.trans (same_place law (u n.succ) (prove intRing intRingLaws (.cons j (.cons p
            (Variables.nil intRing))) (.sub (.add e0 e1) .one) (.add (.sub e0 .one) e1) rfl))
            (ih.right (j.sub Int.one))
      let k := (j.add p)
      (eqv_of_sum law (law.add_congr (h n k) (law.add_congr (law.symm (h n j)) (law.add_congr
          (law.symm (ih.left j)) (law.add_congr (ih.right j) (law.add_congr (ih.right j)
          (law.mul_congr (law.refl ρ) (law.add_congr (law.add_congr right left) (law.neg_congr
          (law.add_congr (ih.right j) (ih.right j)))))))))) (prove r law (.cons (u n.succ.succ k)
          (.cons (u n.succ k) (.cons ρ (.cons (u n.succ (k.add Int.one)) (.cons (u n.succ (k.sub
          Int.one)) (.cons (u n.succ.succ j) (.cons (u n j) (.cons (u n k) (.cons (u n.succ j)
          (.cons (u n.succ (j.add Int.one)) (.cons (u n.succ (j.sub Int.one)) (Variables.nil
          r)))))))))))) (.add e0 (.add (.add (.add e1 e1) (.mul e2 (.sub (.add e3 e4) (.add e1
          e1)))) (.add (.add e5 e6) (.add e7
          (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
          (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
          (.mul e2 (.sub (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero)))))))))))) (.add
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))
          (.add e5 (.add (.add e0 e7)
          (.add (.add (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))) (.mul e2 (.sub
          (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))) (.add e6 (.add e1 (.add e1 (.mul e2 (.sub (.add e3 e4) (.add e1
          e1))))))))) rfl)))) n).left

/-- On a grid of period `N` the fluxes at the two ends of a period are equal. -/
theorem energyFlux_periodic {ρ : A} {u : Nat → Int → A} {N : Nat}
    (p : ∀ n, Periodic r N (u n)) (n : Nat) :
    r.eqv (energyFlux r ρ u n (Int.ofNat N)) (energyFlux r ρ u n Int.zero) :=
  have here (n : Nat) : r.eqv (u n (Int.ofNat N)) (u n Int.zero) :=
    law.trans (same_place law (u n) (prove intRing intRingLaws (.cons (Int.ofNat N) (Variables.nil
        intRing)) e0 (.add .zero e0) rfl)) (p n Int.zero)
  have left : r.eqv (u n.succ (((Int.ofNat N).sub Int.one))) (u n.succ ((Int.zero.sub Int.one))) :=
    law.trans (same_place law (u n.succ) (prove intRing intRingLaws (.cons (Int.ofNat N)
        (Variables.nil intRing)) (.sub e0 .one) (.add (.sub .zero .one) e0) rfl))
      (p n.succ (Int.zero.sub Int.one))
  law.mul_congr (law.refl ρ) (law.mul_congr
    (law.add_congr (here n.succ) (law.neg_congr left))
    (law.add_congr (here n.succ.succ) (law.neg_congr (here n))))

/-- **Conservation of energy.** On a periodic grid the energy of a period is the same at all
times. -/
theorem energy_conserved {ρ : A} {u : Nat → Int → A} {N : Nat}
    (h : ∀ n j, RatioStep r ρ u n j) (zero : Periodic r N (u Nat.zero))
    (one : Periodic r N (u Nat.one)) (n : Nat) :
    r.eqv (energy r ρ u N n) (energy r ρ u N Nat.zero) :=
  let E := energy r ρ u N
  Nat.rec (motive := fun n => r.eqv (E n) (E Nat.zero)) (law.refl _)
    (fun n ih =>
      eqv_of_sum law (law.add_congr (energy_balance law (h n)) (law.add_congr (energyFlux_periodic
          law (periodic_levels law h zero one) n) ih)) (prove r law (.cons (E n.succ) (.cons (E n)
          (.cons (energyFlux r ρ u n (Int.ofNat N)) (.cons (energyFlux r ρ u n (Int.zero)) (.cons
          (E Nat.zero) (Variables.nil r)))))) (.add e0 (.add (.add e1 e2) (.add e3 e4))) (.add e4
          (.add (.add e0 e3) (.add e2 e1))) rfl)) n

end Ring

end Omega.GridScheme
