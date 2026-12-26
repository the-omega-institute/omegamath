/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaInit.Data.Nat.Dvd
public import OmegaMath.Arithmetic.Euclidean.Coprime

/-!
Omega original.

The reduced form of a ratio `s / r`: both numbers divided by their greatest common divisor.
Ratios are compared by cross multiplication, so `a / b` and `s / r` agree when `a·r = s·b`.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

/-! ### Quotients -/

private theorem divMod_zero_divisor (n : Nat) :
    Eq (divMod n Nat.zero) (DivMod.mk Nat.zero n) :=
  Nat.rec (motive := fun n => Eq (divMod n Nat.zero) (DivMod.mk Nat.zero n)) rfl
    (fun _ ih => congrArg (DivMod.step Nat.zero) ih) n

/-- Counting division returns the quotient and the remainder of the Lean core library,
also for the divisor zero. -/
theorem divMod_eq_div_mod (n d : Nat) :
    Eq (divMod n d) (DivMod.mk (Nat.div n d) (Nat.mod n d)) :=
  (eq_zero_or_pos d).elim
    (fun h => Eq.subst (motive := fun d => Eq (divMod n d) (DivMod.mk (Nat.div n d) (Nat.mod n d)))
      h.symm ((divMod_zero_divisor n).trans
        (Eq.map₂ DivMod.mk (Nat.div_zero n).symm (Nat.mod_zero n).symm)))
    (fun h =>
      let spec := divMod_spec n d h
      have whole : Eq ((d.mul (divMod n d).quotient).add (divMod n d).remainder)
          ((d.mul (Nat.div n d)).add (Nat.mod n d)) :=
        spec.left.symm.trans (Nat.div_add_mod n d).symm
      have remainder : Eq (divMod n d).remainder (Nat.mod n d) :=
        divMod_remainder_unique whole spec.right (Nat.mod_lt n h)
      have quotient : Eq (divMod n d).quotient (Nat.div n d) :=
        mul_left_cancel h (Nat.add_right_cancel (whole.trans
          (congrArg (Nat.add (d.mul (Nat.div n d))) remainder.symm)))
      Eq.map₂ DivMod.mk quotient remainder)

/-- A multiple of `d` is `d` times its quotient by `d`. -/
theorem mul_div_eq_of_dvd {d n : Nat} (h : Dvd d n) : Eq (d.mul (Nat.div n d)) n :=
  Nat.mul_div_cancel' h

/-! ### The reduced pair -/

/-- The numerator of `s / r` after division by the greatest common divisor. -/
def reducedNumerator (s r : Nat) : Nat := Nat.div s (gcd s r)

/-- The denominator of `s / r` after division by the greatest common divisor. -/
def reducedDenominator (s r : Nat) : Nat := Nat.div r (gcd s r)

/-- The greatest common divisor times the reduced numerator is the numerator. -/
theorem gcd_mul_reducedNumerator (s r : Nat) :
    Eq ((gcd s r).mul (reducedNumerator s r)) s := mul_div_eq_of_dvd (gcd_dvd_left s r)

/-- The greatest common divisor times the reduced denominator is the denominator. -/
theorem gcd_mul_reducedDenominator (s r : Nat) :
    Eq ((gcd s r).mul (reducedDenominator s r)) r := mul_div_eq_of_dvd (gcd_dvd_right s r)

/-- The reduced denominator is positive exactly when the denominator is positive. -/
theorem reducedDenominator_pos_iff (s r : Nat) :
    Iff (Nat.lt Nat.zero (reducedDenominator s r)) (Nat.lt Nat.zero r) :=
  have factor := gcd_mul_reducedDenominator s r
  Iff.intro
    (fun h => Eq.subst (motive := Nat.lt Nat.zero) factor
      (mul_pos ((eq_zero_or_pos (gcd s r)).elim
        (fun hg => False.elim (ne_of_lt h
          ((congrArg (Nat.div r) hg).trans (Nat.div_zero r)).symm))
        (fun hg => hg)) h))
    (pos_of_dvd_of_pos (Exists.intro (gcd s r)
      (factor.symm.trans (Nat.mul_comm (gcd s r) (reducedDenominator s r)))))

/-- Reduction does not change the ratio. -/
theorem reduced_same_ratio (s r : Nat) :
    Eq ((reducedNumerator s r).mul r) (s.mul (reducedDenominator s r)) :=
  let g := gcd s r
  let a := reducedNumerator s r
  let b := reducedDenominator s r
  (congrArg a.mul (gcd_mul_reducedDenominator s r).symm).trans
    ((Nat.mul_assoc a g b).symm.trans
      (congrArg (fun t : Nat => t.mul b)
        ((Nat.mul_comm a g).trans (gcd_mul_reducedNumerator s r))))

/-- The reduced numerator and denominator are coprime exactly when `s` and `r` are not
both zero. -/
theorem reduced_coprime_iff (s r : Nat) :
    Iff (Eq (gcd (reducedNumerator s r) (reducedDenominator s r)) Nat.one)
      (Or (Nat.lt Nat.zero s) (Nat.lt Nat.zero r)) :=
  let g := gcd s r
  let a := reducedNumerator s r
  let b := reducedDenominator s r
  Iff.intro
    (fun h => (eq_zero_or_pos g).elim
      (fun hg => False.elim (Nat.succ_ne_zero Nat.zero (h.symm.trans
        ((Eq.map₂ gcd ((congrArg (Nat.div s) hg).trans (Nat.div_zero s))
          ((congrArg (Nat.div r) hg).trans (Nat.div_zero r))).trans (gcd_self Nat.zero)))))
      (gcd_pos_iff s r).mp)
    (fun h => mul_left_cancel ((gcd_pos_iff s r).mpr h)
      ((gcd_mul_left g a b).symm.trans
        ((Eq.map₂ gcd (gcd_mul_reducedNumerator s r) (gcd_mul_reducedDenominator s r)).trans
          (Nat.mul_one g).symm)))

private theorem multiple_of_coprime {a b s r : Nat} (hr : Nat.lt Nat.zero r)
    (coprime : Eq (gcd s r) Nat.one) (h : Eq (a.mul r) (s.mul b)) :
    Exists (fun k : Nat => And (Eq a (k.mul s)) (Eq b (k.mul r))) :=
  have divides : Dvd r (s.mul b) :=
    Eq.subst (motive := Dvd r) h (dvd_mul_left r a)
  (dvd_of_dvd_mul_of_gcd_eq_one ((gcd_comm r s).trans coprime) divides).elim (fun k hk =>
    Exists.intro k (And.intro
      (mul_right_cancel hr (h.trans ((congrArg s.mul (hk.trans (Nat.mul_comm r k))).trans
        ((Nat.mul_assoc s k r).symm.trans
          (congrArg (fun t : Nat => t.mul r) (Nat.mul_comm s k))))))
      (hk.trans (Nat.mul_comm r k))))

/-- The pairs with the same ratio as `s / r` are exactly the multiples of the reduced pair. -/
theorem same_ratio_iff_multiple {s r : Nat} (h : Or (Nat.lt Nat.zero s) (Nat.lt Nat.zero r))
    (a b : Nat) :
    Iff (Eq (a.mul r) (s.mul b)) (Exists (fun k : Nat =>
      And (Eq a (k.mul (reducedNumerator s r))) (Eq b (k.mul (reducedDenominator s r))))) :=
  let g := gcd s r
  let p := reducedNumerator s r
  let q := reducedDenominator s r
  have hg : Nat.lt Nat.zero g := (gcd_pos_iff s r).mpr h
  have coprime : Eq (gcd p q) Nat.one := (reduced_coprime_iff s r).mpr h
  have hp : Eq (g.mul p) s := gcd_mul_reducedNumerator s r
  have hq : Eq (g.mul q) r := gcd_mul_reducedDenominator s r
  Iff.intro
    (fun e =>
      have reduced : Eq (a.mul q) (p.mul b) :=
        mul_left_cancel hg ((Nat.mul_left_comm g a q).trans
          ((congrArg a.mul hq).trans (e.trans
            ((congrArg (fun t : Nat => t.mul b) hp).symm.trans (Nat.mul_assoc g p b)))))
      h.elim
        (fun hs =>
          have positive : Nat.lt Nat.zero p := pos_of_dvd_of_pos
            (Exists.intro g (hp.symm.trans (Nat.mul_comm g p))) hs
          (multiple_of_coprime positive ((gcd_comm q p).trans coprime)
            ((Nat.mul_comm b p).trans (reduced.symm.trans (Nat.mul_comm a q)))).elim
            (fun k hk => Exists.intro k (And.intro hk.right hk.left)))
        (fun hr => multiple_of_coprime ((reducedDenominator_pos_iff s r).mpr hr) coprime reduced))
    (fun e => e.elim (fun k hk =>
      (congrArg (fun t : Nat => t.mul r) hk.left).trans
        ((Nat.mul_assoc k p r).trans ((congrArg k.mul (reduced_same_ratio s r)).trans
          ((Nat.mul_left_comm k s q).trans (congrArg s.mul hk.right).symm)))))

/-- A coprime pair has the same ratio as `s / r` exactly when it is the reduced pair. -/
theorem same_ratio_iff_reduced {s r : Nat} (h : Or (Nat.lt Nat.zero s) (Nat.lt Nat.zero r))
    {a b : Nat} (coprime : Eq (gcd a b) Nat.one) :
    Iff (Eq (a.mul r) (s.mul b))
      (And (Eq a (reducedNumerator s r)) (Eq b (reducedDenominator s r))) :=
  Iff.intro
    (fun e => ((same_ratio_iff_multiple h a b).mp e).elim (fun k hk =>
      have one : Eq k Nat.one := (gcd_eq_one_iff a b).mp coprime k
        (Exists.intro _ hk.left) (Exists.intro _ hk.right)
      let drop := fun n => (congrArg (fun t : Nat => t.mul n) one).trans (Nat.one_mul n)
      And.intro (hk.left.trans (drop _)) (hk.right.trans (drop _))))
    (fun e => (congrArg (fun t : Nat => t.mul r) e.left).trans
      ((reduced_same_ratio s r).trans (congrArg s.mul e.right).symm))

/-- Every coprime form of a ratio `s / r` with `r > 0` has denominator `r / gcd(s, r)`. -/
theorem reduced_den {s r a b : Nat} (hr : Nat.lt Nat.zero r)
    (coprime : Eq (gcd a b) Nat.one) (same : Eq (a.mul r) (s.mul b)) :
    Eq b (Nat.div r (gcd s r)) :=
  ((same_ratio_iff_reduced (Or.inr hr) coprime).mp same).right

/-- For `r > 0`, a number `b` is the positive denominator of a coprime form of `s / r`
exactly when `b = r / gcd(s, r)`. -/
theorem reduced_den_iff {s r : Nat} (hr : Nat.lt Nat.zero r) (b : Nat) :
    Iff (Exists (fun a : Nat => And (Nat.lt Nat.zero b)
        (And (Eq (gcd a b) Nat.one) (Eq (a.mul r) (s.mul b)))))
      (Eq b (Nat.div r (gcd s r))) :=
  Iff.intro (fun h => h.elim (fun _ ha => reduced_den hr ha.right.left ha.right.right))
    (fun h => Eq.subst (motive := fun b => Exists (fun a : Nat => And (Nat.lt Nat.zero b)
        (And (Eq (gcd a b) Nat.one) (Eq (a.mul r) (s.mul b))))) h.symm
      (Exists.intro (reducedNumerator s r)
        (And.intro ((reducedDenominator_pos_iff s r).mpr hr)
          (And.intro ((reduced_coprime_iff s r).mpr (Or.inr hr)) (reduced_same_ratio s r)))))

/-- For a signed numerator `n` and `r > 0`, a pair `m / b` with `|m|` and `b` coprime has the
same ratio as `n / r` exactly when `b = r / g` and `m·g = n`, where `g = gcd(|n|, r)`. -/
theorem int_same_ratio_iff_reduced {n m : Int} {r b : Nat} (hr : Nat.lt Nat.zero r)
    (coprime : Eq (gcd m.natAbs b) Nat.one) :
    Iff (Eq (m.mul (Int.ofNat r)) (n.mul (Int.ofNat b)))
      (And (Eq b (Nat.div r (gcd n.natAbs r)))
        (Eq (m.mul (Int.ofNat (gcd n.natAbs r))) n)) :=
  let g := gcd n.natAbs r
  let G := Int.ofNat g
  let B := Int.ofNat b
  have split : Eq b (Nat.div r g) → Eq (m.mul (Int.ofNat r)) ((m.mul G).mul B) := fun hb =>
    have factor : Eq r (g.mul b) :=
      (gcd_mul_reducedDenominator n.natAbs r).symm.trans (congrArg g.mul hb.symm)
    (congrArg (fun t => m.mul (Int.ofNat t)) factor).trans (Int.mul_assoc m G B).symm
  Iff.intro
    (fun h =>
      have absolute : Eq (m.natAbs.mul r) (n.natAbs.mul b) :=
        (Int.natAbs_mul m (Int.ofNat r)).symm.trans
          ((congrArg Int.natAbs h).trans (Int.natAbs_mul n B))
      have den : Eq b (Nat.div r g) := reduced_den hr coprime absolute
      have positive : Nat.lt Nat.zero b := Eq.subst (motive := Nat.lt Nat.zero) den.symm
        ((reducedDenominator_pos_iff n.natAbs r).mpr hr)
      And.intro den (Int.eq_of_mul_eq_mul_right
        (fun e => ne_of_lt positive (Int.ofNat_inj.mp e).symm) ((split den).symm.trans h)))
    (fun h => (split h.left).trans (congrArg (fun t : Int => t.mul B) h.right))

end Omega.Arithmetic
