/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
import OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Data.IntRatio

/-!
Omega original.

Rational values written as one fraction: one plus and one minus a fraction, the inverse of a
fraction, the quotient of two fractions with the same denominator, and positivity.
-/

noncomputable section

@[expose] public section

namespace Omega.IntRatio

/-- Two rational values that are the same term are equal as rational numbers. -/
theorem equivalent_of_eq {x y : IntRatio} (h : Eq x y) : Equivalent x y :=
  Eq.subst (motive := Equivalent x) h (equivalent_refl x)

/-- One plus `n / e` is `(e + n) / e`. -/
theorem one_add_value (n : Int) (e : Nat) (he : Not (Eq e Nat.zero)) :
    Equivalent ((ofInt Int.one).add (value n e)) (value ((Int.ofNat e).add n) e) :=
  (add_congr_left (value_self e he).symm (value n e)).trans
    (value_add_same (Int.ofNat e) n e)

private theorem value_neg (a : Int) (d : Nat) : Eq (value a d).neg (value a.neg d) :=
  Nat.rec (motive := fun d => Eq (value a d).neg (value a.neg d)) rfl (fun _ _ => rfl) d

/-- One minus `n / e` is `(e - n) / e`. -/
theorem one_sub_value (n : Int) (e : Nat) (he : Not (Eq e Nat.zero)) :
    Equivalent ((ofInt Int.one).sub (value n e)) (value ((Int.ofNat e).sub n) e) :=
  (equivalent_of_eq (congrArg (ofInt Int.one).add (value_neg n e))).trans (one_add_value n.neg e he)

/-- The inverse of `k / e` is `e / k` for nonzero natural numbers. -/
theorem inv_value (k e : Nat) (hk : Not (Eq k Nat.zero)) (he : Not (Eq e Nat.zero)) :
    Eq (value (Int.ofNat k) e).inv (value (Int.ofNat e) k) :=
  (Nat.rec (motive := fun k => Not (Eq k Nat.zero) →
      Eq (value (Int.ofNat k) e).inv (value (Int.ofNat e) k))
    (fun h => False.elim (h rfl))
    (fun k _ _ => (Nat.rec (motive := fun e => Not (Eq e Nat.zero) →
        Eq (value (Int.ofNat k.succ) e).inv (value (Int.ofNat e) k.succ))
      (fun h => False.elim (h rfl)) (fun _ _ _ => rfl) e) he) k) hk

/-- The quotient of `n / e` by `k / e` is `n / k`. -/
theorem div_value (n : Int) (k e : Nat) (hk : Not (Eq k Nat.zero))
    (he : Not (Eq e Nat.zero)) :
    Equivalent ((value n e).mul (value (Int.ofNat k) e).inv) (value n k) :=
  (equivalent_of_eq ((congrArg (value n e).mul (inv_value k e hk he)).trans
    ((value_mul n (Int.ofNat e) e k).trans
      (congrArg (value (n.mul (Int.ofNat e))) (Nat.mul_comm e k))))).trans
    (value_scale_of_ne_zero n k e he)

/-- A fraction of two nonzero natural numbers is positive. -/
theorem value_pos {n d : Nat} (hn : Not (Eq n Nat.zero)) (hd : Not (Eq d Nat.zero)) :
    Lt (ofInt Int.zero) (value (Int.ofNat n) d) :=
  And.intro
    ((Nat.rec (motive := fun d => Not (Eq d Nat.zero) →
        Le (ofInt Int.zero) (value (Int.ofNat n) d))
      (fun h => False.elim (h rfl))
      (fun k _ _ => Eq.subst (motive := fun z : Int => z.le ((Int.ofNat n).mul Int.one))
        (Int.zero_mul (Int.ofNat k.succ)).symm
        (Eq.subst (motive := fun z : Int => Int.zero.le z) (Int.mul_one (Int.ofNat n)).symm
          (Int.natCast_nonneg n))) d) hd)
    (fun h => hn (Int.ofNat_inj.mp (((Int.mul_one (Int.ofNat n)).symm.trans
      ((value_cross_iff Int.zero (Int.ofNat n) Nat.zero.succ d (Nat.succ_ne_zero Nat.zero)
        hd).mp h).symm).trans (Int.zero_mul (Int.ofNat d)))))

end Omega.IntRatio
