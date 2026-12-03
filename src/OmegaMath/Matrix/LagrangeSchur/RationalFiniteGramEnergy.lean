/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.BigOperators.RangeBilinear
public import OmegaMath.Matrix.LagrangeSchur.ComplexGram

/-!
Omega original.

Exact finite Gram-energy identities. Weights are real rational FiniteRatio
values; complex features use the existing RatQuadPoly (0,-1) carrier. All ordered
pairs, including the diagonal, are included. No unit-feature hypothesis is needed.
Only existing finite folds are used; no matrix, weighted-sample, or field carrier.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalFiniteGramEnergy

open Polynomial

def moment (w : Nat → FiniteRatio) (z : Nat → RatQuadPoly Int.zero Int.one.neg)
    (n : Nat) : RatQuadPoly Int.zero Int.one.neg :=
  sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing)
    (fun i => QuadPoly.mul rationalRing (QuadPoly.ofScalar rationalRing (w i)) (z i)) n

def energy (w : Nat → FiniteRatio) (K : Nat → Nat → FiniteRatio) (n : Nat) : FiniteRatio :=
  sumRange FiniteRatio.zero FiniteRatio.add (fun i =>
    sumRange FiniteRatio.zero FiniteRatio.add (fun j => ((w i).mul (w j)).mul (K i j)) n) n

/-- A structural equality of fold projections, not equality of rational normal forms. -/
theorem scalar_sum (f : Nat → RatQuadPoly Int.zero Int.one.neg) (n : Nat) :
    Eq ((sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing) f n).scalar)
      (sumRange FiniteRatio.zero FiniteRatio.add (fun i => (f i).scalar) n) :=
  Nat.rec (motive := fun n =>
    Eq ((sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing) f n).scalar)
      (sumRange FiniteRatio.zero FiniteRatio.add (fun i => (f i).scalar) n))
    rfl (fun i ih => congrArg (fun rest : FiniteRatio => rest.add (f i).scalar) ih) n

theorem linear_sum (f : Nat → RatQuadPoly Int.zero Int.one.neg) (n : Nat) :
    Eq ((sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing) f n).linear)
      (sumRange FiniteRatio.zero FiniteRatio.add (fun i => (f i).linear) n) :=
  Nat.rec (motive := fun n =>
    Eq ((sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing) f n).linear)
      (sumRange FiniteRatio.zero FiniteRatio.add (fun i => (f i).linear) n))
    rfl (fun i ih => congrArg (fun rest : FiniteRatio => rest.add (f i).linear) ih) n

theorem scalar_mul_coordinates (a : FiniteRatio) (z : RatQuadPoly Int.zero Int.one.neg) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.mul rationalRing (QuadPoly.ofScalar rationalRing a) z)
      (QuadPoly.pair (a.mul z.scalar) (a.mul z.linear)) :=
  let vars := Variables.cons a (.cons z.scalar (.cons z.linear (Variables.nil rationalRing)))
  And.intro
    (prove rationalRing rationalRingLaws vars
      (.add (.mul e0 e1) (.mul (.neg .one) (.mul .zero e2))) (.mul e0 e1) rfl)
    (prove rationalRing rationalRingLaws vars
      (.add (.add (.mul e0 e2) (.mul .zero e1)) (.mul .zero (.mul .zero e2)))
      (.mul e0 e2) rfl)

theorem moment_scalar (w : Nat → FiniteRatio) (z : Nat → RatQuadPoly Int.zero Int.one.neg) (n : Nat) :
    ((moment w z n).scalar).Equivalent
      (sumRange FiniteRatio.zero FiniteRatio.add (fun i => (w i).mul (z i).scalar) n) :=
  Eq.subst (motive := fun a : FiniteRatio => a.Equivalent
    (sumRange FiniteRatio.zero FiniteRatio.add (fun i => (w i).mul (z i).scalar) n))
    (scalar_sum (fun i => QuadPoly.mul rationalRing (QuadPoly.ofScalar rationalRing (w i)) (z i)) n).symm
    (RangeRing.sum_congr rationalRing rationalRingLaws _ _
      (fun i => (scalar_mul_coordinates (w i) (z i)).left) n)

theorem moment_linear (w : Nat → FiniteRatio) (z : Nat → RatQuadPoly Int.zero Int.one.neg) (n : Nat) :
    ((moment w z n).linear).Equivalent
      (sumRange FiniteRatio.zero FiniteRatio.add (fun i => (w i).mul (z i).linear) n) :=
  Eq.subst (motive := fun a : FiniteRatio => a.Equivalent
    (sumRange FiniteRatio.zero FiniteRatio.add (fun i => (w i).mul (z i).linear) n))
    (linear_sum (fun i => QuadPoly.mul rationalRing (QuadPoly.ofScalar rationalRing (w i)) (z i)) n).symm
    (RangeRing.sum_congr rationalRing rationalRingLaws _ _
      (fun i => (scalar_mul_coordinates (w i) (z i)).right) n)

theorem moment_norm_coordinates (w : Nat → FiniteRatio)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (n : Nat) :
    (QuadPoly.norm rationalRing (moment w z n)).Equivalent
      (rationalRing.add
        (rationalRing.square (sumRange FiniteRatio.zero FiniteRatio.add
          (fun i => (w i).mul (z i).scalar) n))
        (rationalRing.square (sumRange FiniteRatio.zero FiniteRatio.add
          (fun i => (w i).mul (z i).linear) n))) :=
  let hx := moment_scalar w z n
  let hy := moment_linear w z n
  rationalRingLaws.trans (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws (moment w z n))
    (rationalRingLaws.add_congr (rationalRingLaws.mul_congr hx hx) (rationalRingLaws.mul_congr hy hy))

private theorem weighted_inner_coordinates (a b : FiniteRatio)
    (x y : RatQuadPoly Int.zero Int.one.neg) :
    ((a.mul b).mul ((QuadPoly.mul rationalRing (QuadPoly.conj rationalRing x) y).scalar)).Equivalent
      (((a.mul x.scalar).mul (b.mul y.scalar)).add ((a.mul x.linear).mul (b.mul y.linear))) :=
  let vars := Variables.cons a (.cons b (.cons x.scalar (.cons x.linear
    (.cons y.scalar (.cons y.linear (Variables.nil rationalRing))))))
  rationalRingLaws.trans
    (rationalRingLaws.mul_congr (rationalRingLaws.refl (a.mul b))
      (ComplexGram.hermitianRe_eq rationalRing rationalRingLaws (CoordinatePair.of x y)))
    (prove rationalRing rationalRingLaws vars
      (.mul (.mul e0 e1) (.add (.mul e2 e4) (.mul e3 e5)))
      (.add (.mul (.mul e0 e2) (.mul e1 e4)) (.mul (.mul e0 e3) (.mul e1 e5))) rfl)

private theorem two_coordinate_gram (a b : Nat → FiniteRatio) (n : Nat) :
    (sumRange FiniteRatio.zero FiniteRatio.add (fun i =>
      sumRange FiniteRatio.zero FiniteRatio.add
        (fun j => ((a i).mul (a j)).add ((b i).mul (b j))) n) n).Equivalent
      (rationalRing.add
        (rationalRing.square (sumRange FiniteRatio.zero FiniteRatio.add a n))
        (rationalRing.square (sumRange FiniteRatio.zero FiniteRatio.add b n))) :=
  rationalRingLaws.trans
    (RangeBilinear.sum_sum_add rationalRing rationalRingLaws
      (fun i j => (a i).mul (a j)) (fun i j => (b i).mul (b j)) n n)
    (rationalRingLaws.add_congr
      (RangeBilinear.sum_mul_sum rationalRing rationalRingLaws a a n n)
      (RangeBilinear.sum_mul_sum rationalRing rationalRingLaws b b n n))

/-- Exact rank-one Gram energy for arbitrary complex features and REAL rational weights. -/
theorem rank_one (w : Nat → FiniteRatio) (z : Nat → RatQuadPoly Int.zero Int.one.neg) (n : Nat) :
    (energy w (fun i j => (QuadPoly.mul rationalRing (QuadPoly.conj rationalRing (z i)) (z j)).scalar) n).Equivalent
      (QuadPoly.norm rationalRing (moment w z n)) :=
  rationalRingLaws.trans
    (RangeRing.sum_congr rationalRing rationalRingLaws _ _
      (fun i => RangeRing.sum_congr rationalRing rationalRingLaws _ _
        (fun j => weighted_inner_coordinates (w i) (w j) (z i) (z j)) n) n)
    (rationalRingLaws.trans
      (two_coordinate_gram (fun i => (w i).mul (z i).scalar) (fun i => (w i).mul (z i).linear) n)
      (rationalRingLaws.symm (moment_norm_coordinates w z n)))

theorem energy_congr (w : Nat → FiniteRatio) (K L : Nat → Nat → FiniteRatio)
    (h : ∀ i j : Nat, (K i j).Equivalent (L i j)) (n : Nat) :
    (energy w K n).Equivalent (energy w L n) :=
  RangeRing.sum_congr rationalRing rationalRingLaws _ _
    (fun i => RangeRing.sum_congr rationalRing rationalRingLaws _ _
      (fun j => rationalRingLaws.mul_congr (rationalRingLaws.refl ((w i).mul (w j))) (h i j)) n) n

theorem energy_add (w : Nat → FiniteRatio) (K L : Nat → Nat → FiniteRatio) (n : Nat) :
    (energy w (fun i j => (K i j).add (L i j)) n).Equivalent
      ((energy w K n).add (energy w L n)) :=
  rationalRingLaws.trans
    (RangeRing.sum_congr rationalRing rationalRingLaws _ _
      (fun i => RangeRing.sum_congr rationalRing rationalRingLaws _ _
        (fun j => rationalRingLaws.mul_add ((w i).mul (w j)) (K i j) (L i j)) n) n)
    (RangeBilinear.sum_sum_add rationalRing rationalRingLaws
      (fun i j => ((w i).mul (w j)).mul (K i j))
      (fun i j => ((w i).mul (w j)).mul (L i j)) n n)

private theorem mul_sub (a b c : FiniteRatio) :
    (a.mul (b.sub c)).Equivalent ((a.mul b).sub (a.mul c)) :=
  let vars := Variables.cons a (.cons b (.cons c (Variables.nil rationalRing)))
  prove rationalRing rationalRingLaws vars (.mul e0 (.sub e1 e2))
    (.sub (.mul e0 e1) (.mul e0 e2)) rfl

theorem energy_sub (w : Nat → FiniteRatio) (K L : Nat → Nat → FiniteRatio) (n : Nat) :
    (energy w (fun i j => (K i j).sub (L i j)) n).Equivalent
      ((energy w K n).sub (energy w L n)) :=
  rationalRingLaws.trans
    (RangeRing.sum_congr rationalRing rationalRingLaws _ _
      (fun i => RangeRing.sum_congr rationalRing rationalRingLaws _ _
        (fun j => mul_sub ((w i).mul (w j)) (K i j) (L i j)) n) n)
    (RangeBilinear.sum_sum_sub rationalRing rationalRingLaws
      (fun i j => ((w i).mul (w j)).mul (K i j))
      (fun i j => ((w i).mul (w j)).mul (L i j)) n n)

private theorem mul_reorder (a b c : FiniteRatio) :
    (a.mul (b.mul c)).Equivalent (b.mul (a.mul c)) :=
  let vars := Variables.cons a (.cons b (.cons c (Variables.nil rationalRing)))
  prove rationalRing rationalRingLaws vars (.mul e0 (.mul e1 e2)) (.mul e1 (.mul e0 e2)) rfl

theorem energy_scale (w : Nat → FiniteRatio) (a : FiniteRatio) (K : Nat → Nat → FiniteRatio) (n : Nat) :
    (energy w (fun i j => a.mul (K i j)) n).Equivalent (a.mul (energy w K n)) :=
  rationalRingLaws.trans
    (RangeRing.sum_congr rationalRing rationalRingLaws _ _
      (fun i => RangeRing.sum_congr rationalRing rationalRingLaws _ _
        (fun j => mul_reorder ((w i).mul (w j)) a (K i j)) n) n)
    (RangeBilinear.sum_sum_scale rationalRing rationalRingLaws a
      (fun i j => ((w i).mul (w j)).mul (K i j)) n n)

theorem energy_zero (w : Nat → FiniteRatio) (n : Nat) :
    (energy w (fun _ _ => FiniteRatio.zero) n).Equivalent FiniteRatio.zero :=
  rationalRingLaws.trans
    (RangeRing.sum_congr rationalRing rationalRingLaws _ _
      (fun i => rationalRingLaws.trans
        (RangeRing.sum_congr rationalRing rationalRingLaws _ _
          (fun j => rationalRingLaws.mul_zero ((w i).mul (w j))) n)
        (RangeBilinear.sum_zero rationalRing rationalRingLaws n)) n)
    (RangeBilinear.sum_zero rationalRing rationalRingLaws n)

/-- Frequency-fold linearity is proved by its own finite recursion, not a new Fubini frame. -/
theorem energy_sum (w : Nat → FiniteRatio) (K : Nat → Nat → Nat → FiniteRatio) (n count : Nat) :
    (energy w (fun i j => sumRange FiniteRatio.zero FiniteRatio.add (fun h => K h i j) count) n).Equivalent
      (sumRange FiniteRatio.zero FiniteRatio.add (fun h => energy w (K h) n) count) :=
  Nat.rec (motive := fun count =>
    (energy w (fun i j => sumRange FiniteRatio.zero FiniteRatio.add (fun h => K h i j) count) n).Equivalent
      (sumRange FiniteRatio.zero FiniteRatio.add (fun h => energy w (K h) n) count))
    (energy_zero w n)
    (fun count ih => rationalRingLaws.trans
      (energy_add w
        (fun i j => sumRange FiniteRatio.zero FiniteRatio.add (fun h => K h i j) count) (K count) n)
      (rationalRingLaws.add_congr ih (rationalRingLaws.refl (energy w (K count) n)))) count

end Omega.LagrangeSchur.RationalFiniteGramEnergy
