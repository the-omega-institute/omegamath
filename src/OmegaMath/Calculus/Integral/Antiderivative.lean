/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Mesh

/-!
Omega original.

The termwise antiderivative of a polynomial with rational coefficients, and the fact that its
derivative is the polynomial.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open FiniteRatio (Equivalent zero one natDiv)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open CoeffList (coeff hasse)

/-- The coefficients of `p` divided by `k + 1`, `k + 2`, and so on. -/
def divided (p : List FiniteRatio) (k : Nat) : List FiniteRatio :=
  List.rec (motive := fun _ => Nat → List FiniteRatio) (fun _ => List.nil)
    (fun a _ rest k => List.cons (a.mul (natDiv Nat.one k.succ)) (rest k.succ)) p k

/-- The termwise antiderivative `a₀ X + (a₁ / 2) X² + (a₂ / 3) X³ + ...` of
`a₀ + a₁ X + a₂ X² + ...`, with constant term zero. -/
def antiderivative (p : List FiniteRatio) : List FiniteRatio :=
  List.cons zero (divided p Nat.zero)

private theorem coeff_divided (p : List FiniteRatio) : ∀ k i : Nat,
    Equivalent (coeff ratios (divided p k) i)
      ((coeff ratios p i).mul (natDiv Nat.one (k.add i).succ)) :=
  List.rec (motive := fun p => ∀ k i : Nat, Equivalent (coeff ratios (divided p k) i)
      ((coeff ratios p i).mul (natDiv Nat.one (k.add i).succ)))
    (fun _ _ => equivalent_symm (FiniteRatio.zero_mul _))
    (fun a p ih k i => Nat.rec (motive := fun i =>
        Equivalent (coeff ratios (divided (List.cons a p) k) i)
          ((coeff ratios (List.cons a p) i).mul (natDiv Nat.one (k.add i).succ)))
      (equivalent_refl _)
      (fun i _ => Eq.subst (motive := fun m : Nat => Equivalent (coeff ratios (divided p k.succ) i)
          ((coeff ratios p i).mul (natDiv Nat.one m.succ))) (Nat.succ_add k i) (ih k.succ i)) i) p

/-- The constant term of the antiderivative is zero, and its coefficient of degree `i + 1` is the
coefficient of degree `i` of `p` divided by `i + 1`. -/
theorem coeff_antiderivative (p : List FiniteRatio) :
    And (Equivalent (coeff ratios (antiderivative p) Nat.zero) zero)
      (∀ i : Nat, Equivalent (coeff ratios (antiderivative p) i.succ)
        ((coeff ratios p i).mul (natDiv Nat.one i.succ))) :=
  And.intro (equivalent_refl zero) (fun i => Eq.subst
    (motive := fun m : Nat => Equivalent (coeff ratios (divided p Nat.zero) i)
      ((coeff ratios p i).mul (natDiv Nat.one m.succ))) (Nat.zero_add i)
    (coeff_divided p Nat.zero i))

private theorem binomial_one_right (n : Nat) : Eq (Nat.binomial n Nat.one) n :=
  Nat.rec (motive := fun n => Eq (Nat.binomial n Nat.one) n) rfl
    (fun n ih => (Eq.map₂ Nat.add (Nat.binomial_zero_right n) ih).trans
      (Nat.add_comm Nat.zero.succ n)) n

private theorem nsmul_natDiv (m : Nat) :
    Equivalent (ratios.nsmul m.succ (natDiv Nat.one m.succ)) one :=
  have one_pos : Nat.lt Nat.zero Nat.one := Nat.zero_lt_one
  have pos : Nat.lt Nat.zero m.succ := Nat.zero_lt_succ m
  equivalent_trans (Integral.nsmul_eq m.succ (natDiv Nat.one m.succ))
    (equivalent_trans (FiniteRatio.natDiv_mul m.succ Nat.one one_pos pos)
      ((FiniteRatio.natDiv_equivalent_iff (Arithmetic.mul_pos one_pos pos) one_pos).mpr
        ((Nat.mul_one _).trans ((Nat.mul_comm m.succ Nat.one).trans
          ((Nat.mul_one _).symm.trans (Nat.mul_comm (Nat.one.mul m.succ) Nat.one))))))

/-- The derivative of the termwise antiderivative of `p` has the same coefficients as `p`. -/
theorem hasse_antiderivative (p : List FiniteRatio) :
    CoeffList.Same ratios (hasse ratios Nat.one (antiderivative p)) p :=
  fun i =>
    let c := coeff ratios p i
    let u := natDiv Nat.one i.succ
    equivalent_trans (CoeffList.coeff_hasse ratiosLaws Nat.one (antiderivative p) i)
      (equivalent_trans (ratiosLaws.of_eq (congrArg
          (fun m => ratios.nsmul m (coeff ratios (antiderivative p) i.succ))
          (binomial_one_right i.succ)))
        (equivalent_trans (ratiosLaws.nsmul_congr i.succ ((coeff_antiderivative p).right i))
          (equivalent_trans (CoeffList.nsmul_mul_right ratiosLaws i.succ c u)
            (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl c) (nsmul_natDiv i))
              (ratiosLaws.mul_one c)))))

/-- The derivative of the termwise antiderivative of `p` at `x` is `p(x)`. -/
theorem derivative_antiderivative (p : List FiniteRatio) (x : FiniteRatio) :
    Equivalent (derivative Nat.one (antiderivative p) x) (value p x) :=
  CoeffList.aeval_congr ratiosLaws ratiosLaws (ratios.isHom_id ratiosLaws)
    (hasse_antiderivative p) (equivalent_refl x)

end Omega.RatioPolynomial
