/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Hasse

/-!
Omega original.

The exact error of a Taylor polynomial over a commutative semiring. The value `p(x + h)` is the
Taylor polynomial with terms below degree `n` plus `h ^ n` times an explicit polynomial in `h`,
the Taylor quotient, whose coefficients are the higher divided-power derivatives at `x`.
-/

noncomputable section

@[expose] public section

namespace Omega.CoeffList

variable {A : Type u} {relation : A → A → Prop} (R : CommSemiringOps A relation)

/-- The polynomial `c X ^ n`. -/
def monomial (n : Nat) (c : A) : List A :=
  Nat.rec (motive := fun _ => List A) (C c) (fun _ p => List.cons R.zero p) n

/-- The polynomial `q` in `h` with `p(x + h) = p(x) + ... + p^[n-1](x) h ^ (n-1) + h ^ n q(h)`.
Its coefficient of degree `k` is the divided-power derivative of `p` of order `k + n` at `x`. -/
def taylorQuotient {B : Type v} {relation' : B → B → Prop} (S : CommSemiringOps B relation')
    (f : A → B) (n : Nat) (p : List A) (x h : B) : B :=
  eval S (drop n (taylor S f x p)) h

variable {R}

section Values

variable (law : R.Laws)
include law

/-- The value of a polynomial is its constant coefficient plus the point times the value of the
polynomial of the remaining coefficients. -/
theorem eval_eq_add_drop_one (p : List A) (h : A) :
    R.eqv (eval R p h)
      (R.add (coeff R p Nat.zero) (R.mul h (eval R (drop Nat.zero.succ p) h))) :=
  List.rec (motive := fun p => R.eqv (eval R p h)
      (R.add (coeff R p Nat.zero) (R.mul h (eval R (drop Nat.zero.succ p) h))))
    (law.symm (law.add_eq_zero (law.refl R.zero) (law.mul_zero h)))
    (fun a p _ => law.refl (R.add a (R.mul h (eval R p h)))) p

/-- At zero a polynomial takes the value of its constant coefficient. -/
theorem eval_of_zero (p : List A) {h : A} (hz : R.eqv h R.zero) :
    R.eqv (eval R p h) (coeff R p Nat.zero) :=
  law.trans (eval_eq_add_drop_one law p h)
    (law.add_of_right_zero (coeff R p Nat.zero) (law.mul_of_left_zero hz _))

/-- Splitting off the coefficient of degree `n`: the coefficients from degree `n` on evaluate to
the coefficient of degree `n` plus the point times the value of those from degree `n + 1` on. -/
theorem eval_drop (n : Nat) (p : List A) (h : A) :
    R.eqv (eval R (drop n p) h)
      (R.add (coeff R p n) (R.mul h (eval R (drop n.succ p) h))) :=
  law.trans (eval_eq_add_drop_one law (drop n p) h)
    (law.add_right (law.of_eq ((coeff_drop R n p Nat.zero).trans
      (congrArg (coeff R p) (Nat.zero_add n)))) _)

/-- The value of a polynomial is the sum of its terms below degree `n` plus `h ^ n` times the
value of the polynomial of the remaining coefficients. -/
theorem eval_eq_sum_add_drop (n : Nat) (p : List A) (h : A) :
    R.eqv (eval R p h)
      (R.add (R.sum (fun k => R.mul (coeff R p k) (R.pow h k)) n)
        (R.mul (R.pow h n) (eval R (drop n p) h))) :=
  let terms := R.sum (fun k => R.mul (coeff R p k) (R.pow h k))
  Nat.rec (motive := fun n => R.eqv (eval R p h)
      (R.add (terms n) (R.mul (R.pow h n) (eval R (drop n p) h))))
    (law.symm (law.trans (law.zero_add _) (law.one_mul (eval R p h))))
    (fun n ih =>
      let c := coeff R p n
      let rest := eval R (drop n.succ p) h
      let power := R.pow h n
      have split : R.eqv (R.mul power (eval R (drop n p) h))
          (R.add (R.mul c power) (R.mul (R.mul h power) rest)) :=
        law.trans (law.mul_left power (eval_drop law n p h))
          (law.trans (law.mul_add power c (R.mul h rest))
            (law.add_congr (law.mul_comm power c)
              (law.trans (law.mul_left_comm power h rest) (law.symm (law.mul_assoc h power rest)))))
      law.trans ih (law.trans (law.add_left (terms n) split)
        (law.symm (law.add_assoc (terms n) (R.mul c power) _)))) n

/-- The coefficients of `c X ^ n` from degree `n` on are those of the constant `c`. -/
theorem coeff_monomial_add (n : Nat) (c : A) (i : Nat) :
    R.eqv (coeff R (monomial R n c) (i.add n)) (coeff R (C c) i) :=
  Nat.rec (motive := fun n =>
      R.eqv (coeff R (monomial R n c) (i.add n)) (coeff R (C c) i))
    (law.refl (coeff R (C c) i)) (fun _ ih => ih) n

/-- The value of `c X ^ n` at `y` is `c * y ^ n`. -/
theorem eval_monomial (n : Nat) (c y : A) :
    R.eqv (eval R (monomial R n c) y) (R.mul c (R.pow y n)) :=
  Nat.rec (motive := fun n => R.eqv (eval R (monomial R n c) y) (R.mul c (R.pow y n)))
    (law.trans (aeval_C law c y) (law.symm (law.mul_one c)))
    (fun n ih => law.trans (law.zero_add _)
      (law.trans (law.mul_left y ih) (law.mul_left_comm y c (R.pow y n)))) n

/-- A natural multiple of a sum is the sum of the multiples. -/
theorem nsmul_add (n : Nat) (a b : A) :
    R.eqv (R.nsmul n (R.add a b)) (R.add (R.nsmul n a) (R.nsmul n b)) :=
  Nat.rec (motive := fun n =>
      R.eqv (R.nsmul n (R.add a b)) (R.add (R.nsmul n a) (R.nsmul n b)))
    (law.symm (law.add_zero R.zero))
    (fun n ih => law.trans (law.add_right ih (R.add a b))
      (law.add_add_add_comm (R.nsmul n a) (R.nsmul n b) a b)) n

/-- A natural multiple of a product is the product with the multiple of the right factor. -/
theorem nsmul_mul_right (n : Nat) (c a : A) :
    R.eqv (R.nsmul n (R.mul c a)) (R.mul c (R.nsmul n a)) :=
  Nat.rec (motive := fun n => R.eqv (R.nsmul n (R.mul c a)) (R.mul c (R.nsmul n a)))
    (law.symm (law.mul_zero c))
    (fun n ih => law.trans (law.add_right ih (R.mul c a))
      (law.symm (law.mul_add c (R.nsmul n a) a))) n

/-- The divided-power derivative of `c X ^ n` of order `n` is the constant `c`. -/
theorem hasse_monomial (n : Nat) (c : A) : Same R (hasse R n (monomial R n c)) (C c) :=
  fun i => law.trans (coeff_hasse law n (monomial R n c) i)
    (law.trans (law.nsmul_congr (Nat.binomial (i.add n) n) (coeff_monomial_add law n c i))
      (Nat.rec (motive := fun i =>
          R.eqv (R.nsmul (Nat.binomial (i.add n) n) (coeff R (C c) i)) (coeff R (C c) i))
        (law.trans (law.of_eq (congrArg (fun t => R.nsmul t c)
          ((congrArg (fun t => Nat.binomial t n) (Nat.zero_add n)).trans (Nat.binomial_self n))))
          (law.zero_add c))
        (fun i _ => law.nsmul_zero (Nat.binomial (i.succ.add n) n) (law.refl R.zero)) i))

/-- The divided-power derivative of `c p + m X ^ n` of order `n` is `c p^[n] + m`. -/
theorem eval_hasse_affine (n : Nat) (c m : A) (p : List A) (y : A) :
    R.eqv (eval R (hasse R n (add R (smul R c p) (monomial R n m))) y)
      (R.add (R.mul c (eval R (hasse R n p) y)) m) :=
  let q := add R (smul R c p) (monomial R n m)
  have same : Same R (hasse R n q) (add R (smul R c (hasse R n p)) (C m)) := fun i =>
    let b := Nat.binomial (i.add n) n
    let a := coeff R p (i.add n)
    law.trans (coeff_hasse law n q i)
      (law.trans (law.nsmul_congr b (law.trans
          (coeff_add law (smul R c p) (monomial R n m) (i.add n))
          (law.add_right (coeff_smul law c p (i.add n)) _)))
        (law.trans (nsmul_add law b (R.mul c a) (coeff R (monomial R n m) (i.add n)))
          (law.trans_symm
            (law.add_congr
              (law.trans (nsmul_mul_right law b c a)
                (law.mul_left c (law.symm (coeff_hasse law n p i))))
              (law.symm_trans (coeff_hasse law n (monomial R n m) i) (hasse_monomial law n m i)))
            (law.trans (coeff_add law (smul R c (hasse R n p)) (C m) i)
              (law.add_right (coeff_smul law c (hasse R n p) i) _)))))
  law.trans (aeval_congr law law (R.isHom_id law) same (law.refl y))
    (law.trans (aeval_add law (R.isHom_id law) (smul R c (hasse R n p)) (C m) y)
      (law.add_congr (aeval_smul law (R.isHom_id law) c (hasse R n p) y) (aeval_C law m y)))

/-- The coefficients of `c p + m X ^ n` from degree `n` on evaluate to `c` times the value of
those of `p`, plus `m`. -/
theorem eval_drop_affine (n : Nat) (c m : A) (p : List A) (y : A) :
    R.eqv (eval R (drop n (add R (smul R c p) (monomial R n m))) y)
      (R.add (R.mul c (eval R (drop n p) y)) m) :=
  let q := add R (smul R c p) (monomial R n m)
  have same : Same R (drop n q) (add R (smul R c (drop n p)) (C m)) := fun i =>
    law.trans (law.of_eq (coeff_drop R n q i))
      (law.trans (coeff_add law (smul R c p) (monomial R n m) (i.add n))
        (law.trans_symm
          (law.add_congr (law.trans (coeff_smul law c p (i.add n))
              (law.mul_left c (law.of_eq (coeff_drop R n p i).symm)))
            (coeff_monomial_add law n m i))
          (law.trans (coeff_add law (smul R c (drop n p)) (C m) i)
            (law.add_right (coeff_smul law c (drop n p) i) _))))
  law.trans (aeval_congr law law (R.isHom_id law) same (law.refl y))
    (law.trans (aeval_add law (R.isHom_id law) (smul R c (drop n p)) (C m) y)
      (law.add_congr (aeval_smul law (R.isHom_id law) c (drop n p) y) (aeval_C law m y)))

end Values

section Taylor

variable {B : Type v} {relation' : B → B → Prop} {S : CommSemiringOps B relation'}
variable {f : A → B} (law : R.Laws) (lawS : S.Laws) (hf : R.IsHom S f)

include law lawS hf

/-- The exact Taylor formula with remainder: `p(x + h)` is the sum of `p^[k](x) h ^ k` over
`k < n` plus `h ^ n` times the Taylor quotient of order `n`. -/
theorem aeval_add_eq_sum_add_taylorQuotient (n : Nat) (p : List A) (x h : B) :
    S.eqv (aeval S f p (S.add x h))
      (S.add (S.sum (fun k => S.mul (aeval S f (hasse R k p) x) (S.pow h k)) n)
        (S.mul (S.pow h n) (taylorQuotient S f n p x h))) :=
  lawS.symm_trans (aeval_taylor lawS (S.isHom_id lawS) x p h)
    (lawS.trans (eval_eq_sum_add_drop lawS n (taylor S f x p) h)
      (lawS.add_right (lawS.sum_congr n (fun k _ => lawS.mul_right
        (coeff_taylor law lawS hf x p k) (S.pow h k))) _))

/-- The Taylor quotient of order `n` is the derivative `p^[n](x)` plus `h` times the Taylor
quotient of order `n + 1`. -/
theorem taylorQuotient_eq_add (n : Nat) (p : List A) (x h : B) :
    S.eqv (taylorQuotient S f n p x h)
      (S.add (aeval S f (hasse R n p) x) (S.mul h (taylorQuotient S f n.succ p x h))) :=
  lawS.trans (eval_drop lawS n (taylor S f x p) h)
    (lawS.add_right (coeff_taylor law lawS hf x p n) _)

/-- The Taylor quotient of order `n` at the step zero is the derivative `p^[n](x)`. -/
theorem taylorQuotient_of_zero (n : Nat) (p : List A) (x : B) {h : B} (hz : S.eqv h S.zero) :
    S.eqv (taylorQuotient S f n p x h) (aeval S f (hasse R n p) x) :=
  lawS.trans (taylorQuotient_eq_add law lawS hf n p x h)
    (lawS.add_of_right_zero _ (lawS.mul_of_left_zero hz _))

/-- The coefficients of the Taylor quotient of order `n`, as a polynomial in the step, are the
divided-power derivatives of the orders from `n` on. -/
theorem taylorQuotient_eq_sum (n : Nat) (p : List A) (x h : B) (m : Nat)
    (hm : ∀ k, Nat.le m k → R.eqv (coeff R p (k.add n)) R.zero) :
    S.eqv (taylorQuotient S f n p x h)
      (S.sum (fun k => S.mul (aeval S f (hasse R (k.add n) p) x) (S.pow h k)) m) :=
  have read (k : Nat) : S.eqv (coeff S (drop n (taylor S f x p)) k)
      (aeval S f (hasse R (k.add n) p) x) :=
    lawS.trans (lawS.of_eq (coeff_drop S n (taylor S f x p) k))
      (coeff_taylor law lawS hf x p (k.add n))
  have vanish (k : Nat) (hk : Nat.le m k) (i : Nat) :
      R.eqv (coeff R (hasse R (k.add n) p) i) R.zero :=
    law.trans (coeff_hasse law (k.add n) p i)
      (law.nsmul_zero (Nat.binomial (i.add (k.add n)) (k.add n))
        (law.trans (law.of_eq (congrArg (coeff R p) (Nat.add_assoc i k n).symm))
          (hm (i.add k) (Nat.le_trans hk (Nat.le_add_left k i)))))
  lawS.trans (aeval_eq_sum lawS (S.isHom_id lawS) (drop n (taylor S f x p)) h m
      (fun k hk => lawS.trans (read k) (aeval_eq_zero lawS hf (vanish k hk) x)))
    (lawS.sum_congr m (fun k _ => lawS.mul_right (read k) (S.pow h k)))

/-- The exact error of the second-order jet:
`p(x + h) = p(x) + p^[1](x) h + p^[2](x) h² + h³ q(h)` with `q` the Taylor quotient of order
three. -/
theorem aeval_add_eq_jet_add (p : List A) (x h : B) :
    let value := fun k => aeval S f (hasse R k p) x
    let one := Nat.zero.succ
    S.eqv (aeval S f p (S.add x h))
      (S.add (S.add (S.add (aeval S f p x) (S.mul (value one) h))
          (S.mul (value one.succ) (S.mul h h)))
        (S.mul (S.mul h (S.mul h h)) (taylorQuotient S f one.succ.succ p x h))) :=
  have first : S.eqv (S.pow h Nat.zero.succ) h := lawS.mul_one h
  have second : S.eqv (S.pow h Nat.zero.succ.succ) (S.mul h h) := lawS.mul_left h first
  lawS.trans (aeval_add_eq_sum_add_taylorQuotient law lawS hf Nat.zero.succ.succ.succ p x h)
    (lawS.add_congr
      (lawS.add_congr
        (lawS.add_congr
          (lawS.trans (lawS.zero_add _) (lawS.trans (lawS.mul_one _)
            (aeval_congr law lawS hf (hasse_zero law p) (lawS.refl x))))
          (lawS.mul_left _ first))
        (lawS.mul_left _ second))
      (lawS.mul_right (lawS.mul_left h second) _))

/-- Expanding first around `x` and then around `s` is expanding around `x + s`. -/
theorem taylor_taylor (x s : B) (p : List A) :
    Same S (taylor S (fun b => b) s (taylor S f x p)) (taylor S f (S.add x s) p) :=
  let P := poly S
  have lawP : P.Laws := polyLaws lawS
  have hC : S.IsHom P C := C_isHom lawS
  have hCf : R.IsHom P (fun a => C (f a)) := hf.comp hC lawP
  let inner := taylor S f x p
  have left : P.eqv (aeval P C (taylor S (fun b => b) s inner) (X S))
      (aeval P (fun a => C (f a)) p (P.add (C x) (P.add (C s) (X S)))) :=
    lawP.trans (aeval_taylor lawP hC s inner (X S))
      (aeval_taylor lawP hC x p (P.add (C s) (X S)))
  have right : P.eqv (aeval P C (taylor S f (S.add x s) p) (X S))
      (aeval P (fun a => C (f a)) p (P.add (C (S.add x s)) (X S))) :=
    aeval_taylor lawP hC (S.add x s) p (X S)
  have point : P.eqv (P.add (C x) (P.add (C s) (X S))) (P.add (C (S.add x s)) (X S)) :=
    lawP.symm_trans (lawP.add_assoc (C x) (C s) (X S))
      (lawP.add_right (lawP.symm (hC.map_add x s)) (X S))
  lawP.symm_trans (aeval_X_left lawS (taylor S (fun b => b) s inner))
    (lawP.trans left (lawP.trans
      (aeval_congr law lawP hCf (fun k => law.refl (coeff R p k)) point)
      (lawP.symm_trans right (aeval_X_left lawS (taylor S f (S.add x s) p)))))

/-- The divided-power derivative of `p(x + X)` at `s` is that of `p` at `x + s`. -/
theorem eval_hasse_taylor (n : Nat) (p : List A) (x s : B) :
    S.eqv (eval S (hasse S n (taylor S f x p)) s) (aeval S f (hasse R n p) (S.add x s)) :=
  lawS.symm_trans (coeff_taylor lawS lawS (S.isHom_id lawS) s (taylor S f x p) n)
    (lawS.trans (taylor_taylor law lawS hf x s p n)
      (coeff_taylor law lawS hf (S.add x s) p n))

end Taylor

end Omega.CoeffList
