/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.TaylorQuotient
public import OmegaMath.Data.FiniteRatio.MinMax

/-!
Omega original.

Polynomials with exact rational coefficients, their divided-power derivatives and Taylor
quotients, and explicit bounds for their values in terms of the absolute values of the
coefficients.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open FiniteRatio (Le Equivalent zero one abs)
open CoeffList (coeff eval hasse taylor taylorQuotient drop)

/-- The exact finite ratios as a commutative semiring. -/
abbrev ratios : CommSemiringOps FiniteRatio FiniteRatio.Equivalent :=
  rationalRing.toCommSemiringOps

/-- The exact finite ratios satisfy the commutative semiring laws. -/
theorem ratiosLaws : ratios.Laws := rationalRingLaws.toCommSemiringLaws

/-- The value of the polynomial `p` at `x`. -/
def value (p : List FiniteRatio) (x : FiniteRatio) : FiniteRatio := eval ratios p x

/-- The value at `x` of the divided-power derivative of `p` of order `n`, which is the ordinary
derivative of order `n` divided by `n!`. -/
def derivativeAt (n : Nat) (p : List FiniteRatio) (x : FiniteRatio) : FiniteRatio :=
  eval ratios (hasse ratios n p) x

/-- The error of the Taylor polynomial of `p` at `x` with terms below degree `n`, at the step `h`,
divided by `h ^ n`. It is a polynomial in `h` and also defined for `h = 0`. -/
def quotient (n : Nat) (p : List FiniteRatio) (x h : FiniteRatio) : FiniteRatio :=
  taylorQuotient ratios (fun a => a) n p x h

/-- The Taylor polynomial of `p` at `x` with the terms below degree `n`, at the step `h`. -/
def taylorSum (n : Nat) (p : List FiniteRatio) (x h : FiniteRatio) : FiniteRatio :=
  ratios.sum (fun k => (derivativeAt k p x).mul (ratios.pow h k)) n

/-- The polynomial whose coefficients are the absolute values of those of `p`. -/
def absolute (p : List FiniteRatio) : List FiniteRatio :=
  List.rec (motive := fun _ => List FiniteRatio) List.nil (fun a _ rest => List.cons a.abs rest) p

/-- Derivatives at equal points are equal. -/
theorem derivativeAt_congr (n : Nat) (p : List FiniteRatio) {x y : FiniteRatio}
    (h : Equivalent x y) : Equivalent (derivativeAt n p x) (derivativeAt n p y) :=
  CoeffList.aeval_congr ratiosLaws ratiosLaws (ratios.isHom_id ratiosLaws)
    (fun k => ratiosLaws.refl (coeff ratios (hasse ratios n p) k)) h

/-- Values at equal points are equal. -/
theorem value_congr (p : List FiniteRatio) {x y : FiniteRatio}
    (h : Equivalent x y) : Equivalent (value p x) (value p y) :=
  CoeffList.aeval_congr ratiosLaws ratiosLaws (ratios.isHom_id ratiosLaws)
    (fun k => ratiosLaws.refl (coeff ratios p k)) h

/-- The derivative of order zero is the value. -/
theorem derivativeAt_zero (p : List FiniteRatio) (x : FiniteRatio) :
    Equivalent (derivativeAt Nat.zero p x) (value p x) :=
  CoeffList.aeval_congr ratiosLaws ratiosLaws (ratios.isHom_id ratiosLaws)
    (CoeffList.hasse_zero ratiosLaws p) (FiniteRatio.equivalent_refl x)

/-- Each coefficient of `M` is at least the absolute value of that of `L`. -/
def Dominated (L M : List FiniteRatio) : Prop :=
  ∀ k, Le (coeff ratios L k).abs (coeff ratios M k)

private theorem abs_zero_le {x : FiniteRatio} (h : Le zero x) : Le zero.abs x :=
  FiniteRatio.le_congr
    (FiniteRatio.equivalent_symm (FiniteRatio.abs_zero (FiniteRatio.equivalent_refl zero)))
    (FiniteRatio.equivalent_refl x) h

private theorem abs_nsmul_le (n : Nat) {a b : FiniteRatio} (h : Le a.abs b) :
    Le (ratios.nsmul n a).abs (ratios.nsmul n b) :=
  Nat.rec (motive := fun n => Le (ratios.nsmul n a).abs (ratios.nsmul n b))
    (abs_zero_le (FiniteRatio.le_refl zero))
    (fun n ih => FiniteRatio.le_trans (FiniteRatio.abs_add_le (ratios.nsmul n a) a)
      (FiniteRatio.add_le_add ih h)) n

private theorem abs_mul_le {a b c d : FiniteRatio} (h : Le a.abs b) (g : Le c.abs d) :
    Le (a.mul c).abs (b.mul d) :=
  FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (FiniteRatio.abs_mul a c))
    (FiniteRatio.mul_le_mul h g (FiniteRatio.abs_nonneg c)
      (FiniteRatio.le_trans (FiniteRatio.abs_nonneg a) h))

private theorem abs_pow_le {x X : FiniteRatio} (h : Le x.abs X) (n : Nat) :
    Le (ratios.pow x n).abs (ratios.pow X n) :=
  Nat.rec (motive := fun n => Le (ratios.pow x n).abs (ratios.pow X n))
    (FiniteRatio.le_of_equivalent (FiniteRatio.abs_of_nonneg FiniteRatio.zero_le_one))
    (fun _ ih => abs_mul_le h ih) n

private theorem abs_sum_le {f g : Nat → FiniteRatio} (h : ∀ k, Le (f k).abs (g k)) (n : Nat) :
    Le (ratios.sum f n).abs (ratios.sum g n) :=
  Nat.rec (motive := fun n => Le (ratios.sum f n).abs (ratios.sum g n))
    (abs_zero_le (FiniteRatio.le_refl zero))
    (fun n ih => FiniteRatio.le_trans (FiniteRatio.abs_add_le (ratios.sum f n) (f n))
      (FiniteRatio.add_le_add ih (h n))) n

/-- If the coefficients of `M` dominate those of `L` and `|x| ≤ X`, then `|L(x)| ≤ M(X)`. -/
theorem abs_value_le {L M : List FiniteRatio} (h : Dominated L M) {x X : FiniteRatio}
    (hx : Le x.abs X) : Le (value L x).abs (value M X) :=
  let n := (List.length L).add (List.length M)
  have expand (p : List FiniteRatio) (y : FiniteRatio) (hn : Nat.le (List.length p) n) :
      Equivalent (value p y)
        (ratios.sum (fun k => (coeff ratios p k).mul (ratios.pow y k)) n) :=
    CoeffList.aeval_eq_sum ratiosLaws (ratios.isHom_id ratiosLaws) p y n
      (fun k hk => CoeffList.coeff_eq_zero_of_length_le ratiosLaws p k (Nat.le_trans hn hk))
  FiniteRatio.le_congr
    (FiniteRatio.abs_congr (FiniteRatio.equivalent_symm
      (expand L x (Nat.le_add_right (List.length L) (List.length M)))))
    (FiniteRatio.equivalent_symm
      (expand M X (Nat.le_add_left (List.length M) (List.length L))))
    (abs_sum_le (fun k => abs_mul_le (h k) (abs_pow_le hx k)) n)

/-- Domination passes to divided-power derivatives. -/
theorem Dominated.hasse {L M : List FiniteRatio} (h : Dominated L M) (n : Nat) :
    Dominated (CoeffList.hasse ratios n L) (CoeffList.hasse ratios n M) :=
  fun i => FiniteRatio.le_congr
    (FiniteRatio.abs_congr
      (FiniteRatio.equivalent_symm (CoeffList.coeff_hasse ratiosLaws n L i)))
    (FiniteRatio.equivalent_symm (CoeffList.coeff_hasse ratiosLaws n M i))
    (abs_nsmul_le (Nat.binomial (i.add n) n) (h (i.add n)))

/-- Domination passes to the coefficients from some degree on. -/
theorem Dominated.drop {L M : List FiniteRatio} (h : Dominated L M) (n : Nat) :
    Dominated (CoeffList.drop n L) (CoeffList.drop n M) :=
  fun i => Eq.subst (motive := fun a => Le (FiniteRatio.abs a)
      (coeff ratios (CoeffList.drop n M) i)) (CoeffList.coeff_drop ratios n L i).symm
    (Eq.subst (motive := fun b => Le (coeff ratios L (i.add n)).abs b)
      (CoeffList.coeff_drop ratios n M i).symm (h (i.add n)))

/-- The coefficients of a polynomial are dominated by their absolute values. -/
theorem dominated_absolute (p : List FiniteRatio) : Dominated p (absolute p) :=
  List.rec (motive := fun p => Dominated p (absolute p))
    (fun _ => abs_zero_le (FiniteRatio.le_refl zero))
    (fun a p ih k => Nat.rec
      (motive := fun k => Le (coeff ratios (List.cons a p) k).abs
        (coeff ratios (absolute (List.cons a p)) k))
      (FiniteRatio.le_refl a.abs) (fun k _ => ih k) k) p

/-- The derivative of order `n` at a point with `|x| ≤ X` has absolute value at most the
derivative of order `n` at `X` of the polynomial with the absolute values of the coefficients. -/
theorem abs_derivativeAt_le (n : Nat) (p : List FiniteRatio) {x X : FiniteRatio}
    (hx : Le x.abs X) : Le (derivativeAt n p x).abs (derivativeAt n (absolute p) X) :=
  abs_value_le ((dominated_absolute p).hasse n) hx

/-- The coefficients of `p(x + X)` are dominated by those of the polynomial with absolute values
at any bound of `|x|`. -/
theorem dominated_taylor (p : List FiniteRatio) {x X : FiniteRatio} (hx : Le x.abs X) :
    Dominated (taylor ratios (fun a => a) x p) (taylor ratios (fun a => a) X (absolute p)) :=
  have read (q : List FiniteRatio) (y : FiniteRatio) (k : Nat) :
      Equivalent (derivativeAt k q y) (coeff ratios (taylor ratios (fun a => a) y q) k) :=
    FiniteRatio.equivalent_symm
      (CoeffList.coeff_taylor ratiosLaws ratiosLaws (ratios.isHom_id ratiosLaws) y q k)
  fun k => FiniteRatio.le_congr (FiniteRatio.abs_congr (read p x k)) (read (absolute p) X k)
    (abs_derivativeAt_le k p hx)

/-- An explicit bound of the Taylor quotient: if `|x| ≤ X` and `|h| ≤ H`, its absolute value is
at most the Taylor quotient at `X` and `H` of the polynomial with the absolute values of the
coefficients. -/
theorem abs_quotient_le (n : Nat) (p : List FiniteRatio) {x X h H : FiniteRatio}
    (hx : Le x.abs X) (hh : Le h.abs H) :
    Le (quotient n p x h).abs (quotient n (absolute p) X H) :=
  abs_value_le ((dominated_taylor p hx).drop n) hh

end Omega.RatioPolynomial
