/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Basic
public import OmegaInit.Data.Int.Lemmas
public import OmegaMath.Calculus.GridScheme.Bounds
public import OmegaMath.Calculus.GridScheme.Wave.Energy

/-!
Omega original.

The sawtooth `(-1)^j` on the integers, the fastest oscillation of a grid. It shows that the
conditions on the steps of the schemes cannot be dropped.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)

/-- The number `(-1)^n`. -/
def alternating (n : Nat) : FiniteRatio :=
  Nat.rec (motive := fun _ => FiniteRatio) one (fun _ y => y.neg) n

/-- The number `(-1)^j` for an integer `j`. -/
def sawtooth (j : Int) : FiniteRatio :=
  Int.casesOn (motive := fun _ => FiniteRatio) j alternating (fun n => alternating n.succ)

/-- One step to the right changes the sign. -/
theorem sawtooth_right (j : Int) : Equivalent (sawtooth (j.add Int.one)) (sawtooth j).neg :=
  have twice (x : FiniteRatio) : Equivalent x x.neg.neg := prove rationalRing rationalRingLaws
      (.cons x (Variables.nil rationalRing)) e0 (.neg (.neg e0)) rfl
  Int.casesOn (motive := fun j => Equivalent (sawtooth (j.add Int.one)) (sawtooth j).neg) j
    (fun _ => equivalent_refl _)
    (fun n => Nat.casesOn (motive := fun n =>
        Equivalent (sawtooth ((Int.negSucc n).add Int.one)) (sawtooth (Int.negSucc n)).neg) n
      (twice one) (fun n => twice (alternating n.succ)))

/-- One step to the left changes the sign. -/
theorem sawtooth_left (j : Int) : Equivalent (sawtooth (j.sub Int.one)) (sawtooth j).neg :=
  have back : Equivalent (sawtooth ((j.sub Int.one).add Int.one)) (sawtooth j) :=
    same_place rationalRingLaws sawtooth (prove intRing intRingLaws (.cons j (Variables.nil
        intRing)) (.add (.sub e0 .one) .one) e0 rfl)
  (eqv_of_certificate (add_congr (sawtooth_right (j.sub Int.one)) (equivalent_symm back)) (prove
      rationalRing rationalRingLaws (.cons (sawtooth (j.sub Int.one)) (.cons (sawtooth
      ((j.sub Int.one).add Int.one)) (.cons (sawtooth j) (Variables.nil rationalRing)))) (.add e0
      (.add (.neg e0) e1)) (.add (.neg e2) (.add e1 e2)) rfl))

/-- The square of `(-1)^n` is one. -/
theorem alternating_square (n : Nat) :
    Equivalent ((alternating n).mul (alternating n)) one :=
  Nat.rec (motive := fun n => Equivalent ((alternating n).mul (alternating n)) one)
    (rationalRingLaws.mul_one one)
    (fun n ih => eqv_of_certificate ih (prove rationalRing rationalRingLaws (.cons (alternating n)
        (Variables.nil rationalRing)) (.add (.mul (.neg e0) (.neg e0)) .one) (.add .one (.mul e0
        e0)) rfl)) n

/-- The square of the sawtooth is one. -/
theorem sawtooth_square (j : Int) : Equivalent ((sawtooth j).mul (sawtooth j)) one :=
  Int.casesOn (motive := fun j => Equivalent ((sawtooth j).mul (sawtooth j)) one) j
    alternating_square (fun n => alternating_square n.succ)

/-- The absolute value of `(-1)^n` is one. -/
theorem abs_alternating (n : Nat) : Equivalent (alternating n).abs one :=
  Nat.rec (motive := fun n => Equivalent (alternating n).abs one)
    (FiniteRatio.abs_of_nonneg FiniteRatio.zero_le_one)
    (fun n ih => equivalent_trans (FiniteRatio.abs_neg (alternating n)) ih) n

/-- The absolute value of the sawtooth is one. -/
theorem abs_sawtooth (j : Int) : Equivalent (sawtooth j).abs one :=
  Int.casesOn (motive := fun j => Equivalent (sawtooth j).abs one) j
    abs_alternating (fun n => abs_alternating n.succ)

/-- The sawtooth has every even period. -/
theorem sawtooth_periodic (m : Nat) : Periodic rationalRing (m.add m) sawtooth := fun j =>
  Nat.rec (motive := fun m => Equivalent (sawtooth ((j.add (Int.ofNat (m.add m))))) (sawtooth j))
    (same_place rationalRingLaws sawtooth (prove intRing intRingLaws (.cons j (Variables.nil
        intRing)) (.add e0 .zero) e0 rfl))
    (fun m ih =>
      let k := (j.add ((Int.ofNat m).add (Int.ofNat m)))
      have far : Equivalent (sawtooth ((j.add (((Int.ofNat m).add Int.one).add ((Int.ofNat m).add
          Int.one)))))
          (sawtooth (((k.add Int.one).add Int.one))) :=
        same_place rationalRingLaws sawtooth
          (prove intRing intRingLaws (.cons j (.cons (Int.ofNat m) (Variables.nil intRing)))
              (.add e0 (.add (.add e1 .one) (.add e1 .one))) (.add (.add (.add e0 (.add e1 e1))
              .one) .one) rfl)
      equivalent_trans far (equivalent_trans (sawtooth_right (k.add Int.one))
        (equivalent_trans (FiniteRatio.neg_congr (sawtooth_right k))
          (equivalent_trans (prove rationalRing rationalRingLaws (.cons (sawtooth k) (Variables.nil
              rationalRing)) (.neg (.neg e0)) e0 rfl) ih)))) m

end Omega.GridScheme
