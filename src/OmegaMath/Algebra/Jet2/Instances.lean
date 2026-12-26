/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Jet2
public import OmegaMath.Algebra.QuadraticExt.Units
public import OmegaMath.Data.FiniteRatio.Order

/-!
Omega original.

The unit criterion for second-order jets over the integers and over the finite ratios. Over the
ratios "nonzero" and "invertible" say the same about the constant coefficient; over the integers
they do not, and `2 + η` has no inverse.
-/

noncomputable section

@[expose] public section

namespace Omega.RingJet2

/-- A jet with integer coefficients is invertible exactly when its constant coefficient is `1`
or `-1`. -/
theorem exists_inverse_int_iff (b : RingJet2 Int) :
    Iff (Exists fun c => Equivalent intRing (mul intRing b c) (const intRing Int.one))
      (Or (Eq b.j0 Int.one) (Eq b.j0 Int.one.neg)) :=
  let criterion := exists_inverse_iff intRingLaws b
  Iff.intro
    (fun h => (criterion.mp h).elim fun u hu =>
      (QuadPoly.int_natAbs_eq_one_iff b.j0).mp
        (QuadPoly.nat_eq_one_of_mul_eq_one
          ((Int.natAbs_mul b.j0 u).symm.trans (congrArg Int.natAbs hu))))
    (fun h => criterion.mpr (Exists.intro b.j0 (h.elim
      (fun e => (Eq.map₂ Int.mul e e).trans (Int.mul_one Int.one))
      (fun e => (Eq.map₂ Int.mul e e).trans
        ((Int.neg_mul_neg Int.one Int.one).trans (Int.mul_one Int.one))))))

/-- The integer jet `2 + η` has a nonzero constant coefficient and no inverse, so "nonzero" cannot
replace "invertible" in the unit criterion. -/
theorem two_add_eta_not_invertible :
    Not (Exists fun c =>
      Equivalent intRing (mul intRing ⟨Int.two, Int.one, Int.zero⟩ c) (const intRing Int.one)) :=
  fun h => ((exists_inverse_int_iff ⟨Int.two, Int.one, Int.zero⟩).mp h).elim
    (fun e => Nat.succ_ne_zero Nat.zero (Nat.succ.inj (Int.ofNat.inj e)))
    (fun e => Nat.succ_ne_zero Nat.zero (Nat.succ.inj (congrArg Int.natAbs e)))

/-- A jet with finite-ratio coefficients is invertible exactly when its constant coefficient is
not zero. -/
theorem exists_inverse_ratio_iff (b : RingJet2 FiniteRatio) :
    Iff (Exists fun c =>
        Equivalent rationalRing (mul rationalRing b c) (const rationalRing FiniteRatio.one))
      (Not (FiniteRatio.Equivalent b.j0 FiniteRatio.zero)) :=
  let criterion := exists_inverse_iff rationalRingLaws b
  Iff.intro
    (fun h e => (criterion.mp h).elim fun _ hu =>
      FiniteRatio.ne_zero_of_pos FiniteRatio.zero_lt_one
        (FiniteRatio.equivalent_trans (FiniteRatio.equivalent_symm hu)
          (FiniteRatio.mul_eq_zero_iff.mpr (Or.inl e))))
    (fun h => criterion.mpr (Exists.intro b.j0.inv (FiniteRatio.mul_inv_cancel_of_ne h)))

/-- For a jet with nonzero constant coefficient over the finite ratios, being an inverse and being
given by the formula at the reciprocal of that coefficient are the same. -/
theorem mul_equivalent_one_ratio_iff {b : RingJet2 FiniteRatio}
    (h : Not (FiniteRatio.Equivalent b.j0 FiniteRatio.zero)) (c : RingJet2 FiniteRatio) :
    Iff (Equivalent rationalRing (mul rationalRing b c) (const rationalRing FiniteRatio.one))
      (Equivalent rationalRing c (inv rationalRing b.j0.inv b)) :=
  let l := ringLaws rationalRingLaws
  have solves := mul_inv rationalRingLaws (FiniteRatio.mul_inv_cancel_of_ne h)
  Iff.intro (fun hc => inverse_unique rationalRingLaws hc solves)
    (fun hc => l.trans (l.mul_congr (l.refl b) hc) solves)

end Omega.RingJet2
