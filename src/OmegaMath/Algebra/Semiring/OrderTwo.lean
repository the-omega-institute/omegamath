/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.ChainRule

/-!
Omega original.

The low order cases of jet substitution and of the chain rule, written out over a
commutative semiring: `(p ∘ q)^[1] = (p^[1] ∘ q) q^[1]` and
`(p ∘ q)^[2] = (p^[1] ∘ q) q^[2] + (p^[2] ∘ q) (q^[1])²`, and
`(p ∘ q)^[3] = (p^[1] ∘ q) q^[3] + 2 (p^[2] ∘ q) q^[1] q^[2] + (p^[3] ∘ q) (q^[1])³`.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace SemiringJet

variable {A : Type u} {relation : A → A → Prop} {R : CommSemiringOps A relation} (law : R.Laws)
include law

private theorem pow_one_apply (n : Nat) (d : Nat → A) (k : Nat) :
    R.eqv ((jets R n).pow d Nat.zero.succ k) (d k) :=
  (jetsLaws law k).mul_one d k (Nat.le_refl k)

private theorem pow_two_apply (n : Nat) {d : Nat → A} (hd : R.eqv (d Nat.zero) R.zero) :
    R.eqv ((jets R n).pow d Nat.zero.succ.succ Nat.zero.succ.succ)
      (R.mul (d Nat.zero.succ) (d Nat.zero.succ)) :=
  let once := (jets R n).pow d Nat.zero.succ
  law.trans (law.add_of_left_zero (law.mul_of_left_zero hd (once Nat.zero.succ.succ))
      (R.add (R.mul (d Nat.zero.succ) (once Nat.zero.succ))
        (R.mul (d Nat.zero.succ.succ) (once Nat.zero))))
    (law.trans
      (law.add_of_right_zero (R.mul (d Nat.zero.succ) (once Nat.zero.succ))
        (law.mul_of_right_zero (d Nat.zero.succ.succ)
          (law.trans (pow_one_apply law n d Nat.zero) hd)))
      (law.mul_left (d Nat.zero.succ) (pow_one_apply law n d Nat.zero.succ)))

/-- The sum of `v j * (d ^ j)_1` over `j ≤ 1` is `v 1 * d 1`. -/
theorem sum_pow_one (n : Nat) (v d : Nat → A) :
    R.eqv (R.sum (fun j => R.mul (v j) ((jets R n).pow d j Nat.zero.succ)) Nat.zero.succ.succ)
      (R.mul (v Nat.zero.succ) (d Nat.zero.succ)) :=
  law.trans
    (law.add_of_left_zero (law.add_eq_zero (law.refl R.zero) (law.mul_zero (v Nat.zero)))
      (R.mul (v Nat.zero.succ) ((jets R n).pow d Nat.zero.succ Nat.zero.succ)))
    (law.mul_left (v Nat.zero.succ) (pow_one_apply law n d Nat.zero.succ))

/-- For a jet `d` without constant coefficient the sum of `v j * (d ^ j)_2` over `j ≤ 2` is
`v 1 * d 2 + v 2 * (d 1 * d 1)`. -/
theorem sum_pow_two (n : Nat) (v : Nat → A) {d : Nat → A} (hd : R.eqv (d Nat.zero) R.zero) :
    R.eqv (R.sum (fun j => R.mul (v j) ((jets R n).pow d j Nat.zero.succ.succ))
        Nat.zero.succ.succ.succ)
      (R.add (R.mul (v Nat.zero.succ) (d Nat.zero.succ.succ))
        (R.mul (v Nat.zero.succ.succ) (R.mul (d Nat.zero.succ) (d Nat.zero.succ)))) :=
  law.add_congr
    (law.trans
      (law.add_of_left_zero (law.add_eq_zero (law.refl R.zero) (law.mul_zero (v Nat.zero)))
        (R.mul (v Nat.zero.succ) ((jets R n).pow d Nat.zero.succ Nat.zero.succ.succ)))
      (law.mul_left (v Nat.zero.succ) (pow_one_apply law n d Nat.zero.succ.succ)))
    (law.mul_left (v Nat.zero.succ.succ) (pow_two_apply law n hd))

/-- For a jet `d` without constant coefficient the sum of `v j * (d ^ j)_3` over `j ≤ 3` is
`v 1 * d 3 + 2 * (v 2 * (d 1 * d 2)) + v 3 * (d 1 * (d 1 * d 1))`. -/
theorem sum_pow_three (n : Nat) (v : Nat → A) {d : Nat → A} (hd : R.eqv (d Nat.zero) R.zero) :
    let one := Nat.zero.succ
    let two := one.succ
    let three := two.succ
    R.eqv (R.sum (fun j => R.mul (v j) ((jets R n).pow d j three)) three.succ)
      (R.add (R.add (R.mul (v one) (d three))
          (R.nsmul two (R.mul (v two) (R.mul (d one) (d two)))))
        (R.mul (v three) (R.mul (d one) (R.mul (d one) (d one))))) :=
  let one := Nat.zero.succ
  let two := one.succ
  let three := two.succ
  let power := (jets R n).pow d
  let mixed := R.mul (d one) (d two)
  have once (k : Nat) : R.eqv (power one k) (d k) := pow_one_apply law n d k
  have low (j k : Nat) (h : Nat.lt k j) : R.eqv (power j k) R.zero :=
    pow_apply_eq_zero law n hd j h
  have square : R.eqv (power two three) (R.add mixed mixed) :=
    law.trans (law.add_of_left_zero (law.mul_of_left_zero hd (power one three)) _)
      (law.add_congr (law.mul_left (d one) (once two))
        (law.trans
          (law.add_of_right_zero (R.mul (d two) (power one one))
            (law.mul_of_right_zero (d three) (low one Nat.zero (Nat.le_refl one))))
          (law.trans (law.mul_left (d two) (once one)) (law.mul_comm (d two) (d one)))))
  have cube : R.eqv (power three three) (R.mul (d one) (R.mul (d one) (d one))) :=
    law.trans (law.add_of_left_zero (law.mul_of_left_zero hd (power two three)) _)
      (law.trans
        (law.add_of_right_zero (R.mul (d one) (power two two))
          (law.add_eq_zero
            (law.mul_of_right_zero (d two) (low two one (Nat.le_refl two)))
            (law.mul_of_right_zero (d three)
              (low two Nat.zero (Nat.succ_le_succ (Nat.zero_le one))))))
        (law.mul_left (d one) (pow_two_apply law n hd)))
  law.add_congr
    (law.add_congr
      (law.trans
        (law.add_of_left_zero (law.add_eq_zero (law.refl R.zero) (law.mul_zero (v Nat.zero)))
          (R.mul (v one) (power one three)))
        (law.mul_left (v one) (once three)))
      (law.trans (law.mul_left (v two) square)
        (law.trans (law.mul_add (v two) mixed mixed)
          (law.add_right (law.symm (law.zero_add (R.mul (v two) mixed)))
            (R.mul (v two) mixed)))))
    (law.mul_left (v three) cube)

/-- In the jets of order two, substituting `r + d` with `d` free of a constant coefficient gives
the coefficients `p(r)`, `p^[1](r) d₁` and `p^[1](r) d₂ + p^[2](r) d₁²`. -/
theorem aeval_jet_order_two (p : List A) (r : A) {d : Nat → A}
    (hd : R.eqv (d Nat.zero) R.zero) :
    let two := Nat.zero.succ.succ
    let value := CoeffList.aeval (jets R two) (const R) p ((jets R two).add (const R r) d)
    let derivative := fun k => CoeffList.eval R (CoeffList.hasse R k p) r
    And (R.eqv (value Nat.zero) (CoeffList.eval R p r))
      (And (R.eqv (value Nat.zero.succ) (R.mul (derivative Nat.zero.succ) (d Nat.zero.succ)))
        (R.eqv (value two) (R.add (R.mul (derivative Nat.zero.succ) (d two))
          (R.mul (derivative two) (R.mul (d Nat.zero.succ) (d Nat.zero.succ)))))) :=
  let two := Nat.zero.succ.succ
  let derivative := fun k => CoeffList.eval R (CoeffList.hasse R k p) r
  have read := aeval_jet law two p r hd
  And.intro
    (law.trans (read Nat.zero (Nat.zero_le two))
      (law.trans (law.zero_add (R.mul (derivative Nat.zero) R.one))
        (law.trans (law.mul_one (derivative Nat.zero))
          (CoeffList.aeval_congr law law (R.isHom_id law) (CoeffList.hasse_zero law p)
            (law.refl r)))))
    (And.intro
      (law.trans (read Nat.zero.succ (Nat.le.step (Nat.le_refl Nat.zero.succ)))
        (sum_pow_one law two derivative d))
      (law.trans (read two (Nat.le_refl two)) (sum_pow_two law two derivative hd)))

end SemiringJet

namespace CoeffList

variable {A : Type u} {relation : A → A → Prop} {R : CommSemiringOps A relation} (law : R.Laws)
include law

/-- The chain rule of order one: `(p ∘ q)^[1] = (p^[1] ∘ q) q^[1]`. -/
theorem hasse_comp_one (p q : List A) :
    Same R (hasse R Nat.zero.succ (comp R p q))
      (mul R (comp R (hasse R Nat.zero.succ p) q) (hasse R Nat.zero.succ q)) :=
  let S := poly R
  let lawS : S.Laws := polyLaws law
  let one := Nat.zero.succ
  let f := fun i => hasse R i q
  let v := fun j => comp R (hasse R j p) q
  let d := coeff S (increment S f one)
  lawS.trans (hasse_comp_eq_sum law p q one)
    (lawS.trans
      (lawS.sum_congr one.succ (fun j _ => lawS.mul_left (v j)
        (coeff_pow lawS (n := one) (fun i _ => lawS.refl (d i)) j one (Nat.le_refl one))))
      (lawS.trans (SemiringJet.sum_pow_one lawS one v d)
        (lawS.mul_left (v one) (coeff_increment lawS f (Nat.le_refl one)))))

/-- The chain rule of order two:
`(p ∘ q)^[2] = (p^[1] ∘ q) q^[2] + (p^[2] ∘ q) (q^[1])²`. -/
theorem hasse_comp_two (p q : List A) :
    Same R (hasse R Nat.zero.succ.succ (comp R p q))
      (add R (mul R (comp R (hasse R Nat.zero.succ p) q) (hasse R Nat.zero.succ.succ q))
        (mul R (comp R (hasse R Nat.zero.succ.succ p) q)
          (mul R (hasse R Nat.zero.succ q) (hasse R Nat.zero.succ q)))) :=
  let S := poly R
  let lawS : S.Laws := polyLaws law
  let two := Nat.zero.succ.succ
  let f := fun i => hasse R i q
  let v := fun j => comp R (hasse R j p) q
  let d := coeff S (increment S f two)
  have first : S.eqv (d Nat.zero.succ) (f Nat.zero.succ) :=
    coeff_increment lawS f (Nat.le.step (Nat.le_refl Nat.zero.succ))
  lawS.trans (hasse_comp_eq_sum law p q two)
    (lawS.trans
      (lawS.sum_congr two.succ (fun j _ => lawS.mul_left (v j)
        (coeff_pow lawS (n := two) (fun i _ => lawS.refl (d i)) j two (Nat.le_refl two))))
      (lawS.trans
        (SemiringJet.sum_pow_two lawS two v (coeff_increment_zero lawS f two))
        (lawS.add_congr
          (lawS.mul_left (v Nat.zero.succ) (coeff_increment lawS f (Nat.le_refl two)))
          (lawS.mul_left (v two) (lawS.mul_congr first first)))))

/-- The chain rule of order three:
`(p ∘ q)^[3] = (p^[1] ∘ q) q^[3] + 2 (p^[2] ∘ q) q^[1] q^[2] + (p^[3] ∘ q) (q^[1])³`. -/
theorem hasse_comp_three (p q : List A) :
    let one := Nat.zero.succ
    let two := one.succ
    let three := two.succ
    let outer := fun j => comp R (hasse R j p) q
    let inner := fun i => hasse R i q
    Same R (hasse R three (comp R p q))
      (add R
        (add R (mul R (outer one) (inner three))
          ((poly R).nsmul two (mul R (outer two) (mul R (inner one) (inner two)))))
        (mul R (outer three) (mul R (inner one) (mul R (inner one) (inner one))))) :=
  let S := poly R
  let lawS : S.Laws := polyLaws law
  let one := Nat.zero.succ
  let two := one.succ
  let three := two.succ
  let f := fun i => hasse R i q
  let v := fun j => comp R (hasse R j p) q
  let d := coeff S (increment S f three)
  have first : S.eqv (d one) (f one) :=
    coeff_increment lawS f (Nat.le.step (Nat.le.step (Nat.le_refl one)))
  have second : S.eqv (d two) (f two) :=
    coeff_increment lawS f (Nat.le.step (Nat.le_refl two))
  lawS.trans (hasse_comp_eq_sum law p q three)
    (lawS.trans
      (lawS.sum_congr three.succ (fun j _ => lawS.mul_left (v j)
        (coeff_pow lawS (n := three) (fun i _ => lawS.refl (d i)) j three (Nat.le_refl three))))
      (lawS.trans
        (SemiringJet.sum_pow_three lawS three v (coeff_increment_zero lawS f three))
        (lawS.add_congr
          (lawS.add_congr
            (lawS.mul_left (v one) (coeff_increment lawS f (Nat.le_refl three)))
            (lawS.nsmul_congr two (lawS.mul_left (v two) (lawS.mul_congr first second))))
          (lawS.mul_left (v three) (lawS.mul_congr first (lawS.mul_congr first first))))))

end CoeffList
end Omega
