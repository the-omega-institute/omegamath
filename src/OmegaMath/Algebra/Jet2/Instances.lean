/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Jet2
public import OmegaMath.Data.Int.Units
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
      Int.natAbs_eq_one_iff.mp
        (Nat.eq_one_of_mul_eq_one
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

/-- A finite-ratio jet `c` is an inverse of `b` exactly when the constant coefficient of `b` is not
zero and `c` is given by the inverse formula at the reciprocal of that coefficient. -/
theorem mul_equivalent_one_ratio_iff (b c : RingJet2 FiniteRatio) :
    Iff (Equivalent rationalRing (mul rationalRing b c) (const rationalRing FiniteRatio.one))
      (And (Not (FiniteRatio.Equivalent b.j0 FiniteRatio.zero))
        (Equivalent rationalRing c (inv rationalRing b.j0.inv b))) :=
  let l := ringLaws rationalRingLaws
  have solves (h : Not (FiniteRatio.Equivalent b.j0 FiniteRatio.zero)) :=
    mul_inv rationalRingLaws (FiniteRatio.mul_inv_cancel_of_ne h)
  Iff.intro
    (fun hc =>
      have h := (exists_inverse_ratio_iff b).mp (Exists.intro c hc)
      And.intro h (inverse_unique rationalRingLaws hc (solves h)))
    (fun h => l.trans (l.mul_congr (l.refl b) h.right) (solves h.left))

end Omega.RingJet2
