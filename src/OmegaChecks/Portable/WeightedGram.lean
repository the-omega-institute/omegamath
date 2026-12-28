/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Algebra.Determinant.Product
public import OmegaMath.Matrix.RationalKernelRank

/-! A minor of a finite rational weighted product, with independent left and right samples. -/

noncomputable section
@[expose] public section

namespace OmegaChecks.Portable.WeightedGram

open Omega
open Omega.Determinant
open Omega.FiniteRatio (Equivalent one zero)

abbrev entry (n : Nat) (b c : Nat → Nat → FiniteRatio) (w : Nat → FiniteRatio)
    (i k : Nat) : FiniteRatio :=
  sumFrom rationalRing n 0 (fun j => ((b i j).mul (w j)).mul (c k j))

/-- Select rows of the two samples separately. Rank by minors is exactly `n` when one such
minor is nonzero and every larger minor vanishes. The latter needs no independence assumptions. -/
theorem certificate (n : Nat) (b c : Nat → Nat → FiniteRatio) (w : Nat → FiniteRatio)
    (weights : ∀ j, Nat.lt j n → Not (Equivalent (w j) zero))
    (left : Not (Equivalent (det rationalRing n b) zero))
    (right : Not (Equivalent (det rationalRing n (fun j k => c k j)) zero)) :
    And (Not (Equivalent (det rationalRing n (entry n b c w)) zero))
      (∀ (m : Nat) (u v : Nat → Nat → FiniteRatio),
        Equivalent (det rationalRing (m.succ.add n) (entry n u v w)) zero) :=
  And.intro
    (det_weighted_gram_ne_zero rationalRing rationalRingLaws
      KernelRank.rational_domain.no_zero_divisors KernelRank.rational_domain.one_ne_zero
      n b c w weights left right)
    (fun m u v => det_weighted_gram_of_few rationalRing rationalRingLaws m n u v w)

/-- In the symmetric one-point case the sample is [1] on both sides. -/
theorem onePoint :
    Not (Equivalent (det rationalRing 1 (entry 1 (fun _ _ => one) (fun _ _ => one)
      (fun _ => one))) zero) :=
  have nz : Not (Equivalent one zero) := KernelRank.rational_domain.one_ne_zero
  (certificate 1 (fun _ _ => one) (fun _ _ => one) (fun _ => one)
    (fun _ _ => nz) nz nz).left

theorem zeroWeight :
    Equivalent (det rationalRing 1 (entry 1 (fun _ _ => one) (fun _ _ => one)
      (fun _ => zero))) zero := rfl

theorem zeroColumn :
    Equivalent (det rationalRing 1 (entry 1 (fun _ _ => zero) (fun _ _ => one)
      (fun _ => one))) zero := rfl

theorem repeatedRows :
    Equivalent (det rationalRing 2 (entry 2 (fun _ _ => one) (fun _ _ => one)
      (fun _ => one))) zero := rfl

theorem empty (b c : Nat → Nat → FiniteRatio) (w : Nat → FiniteRatio) :
    Equivalent (det rationalRing 0 (entry 0 b c w)) one := rationalRingLaws.refl one

end OmegaChecks.Portable.WeightedGram
