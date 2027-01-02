/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Polynomial.Semiring
public import OmegaMath.Arithmetic.RatioInterval.Range
public import OmegaMath.Calculus.Functions.Taylor.Remainder
public import OmegaMath.Calculus.Integral.Polynomial

/-!
Omega original.

Polynomials with rational coefficients as stream functions. The divided-power derivatives of a
polynomial are divided derivatives of its stream function, the error of the Taylor polynomial as a
stream function is the rational error, and the Taylor formula for stream functions gives back the
error formula for polynomials.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open Omega.Polynomial (Variables prove e0 e1)
open FiniteRatio (Le Lt Equivalent zero one natDiv equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Ordered Overlap Mem Same point inside_trans inside_refl same_symm
  same_trans same_refl)
open RatioPolynomial (ratios ratiosLaws intervalPow derivativeAt value horner error)
open CoeffList (coeff hasse coeff_hasse)

/-- The absorption rule `(k + 1) C(i + k + 1, k + 1) = (i + 1) C(i + k + 1, k)`. -/
theorem succ_mul_binomial (i k : Nat) :
    Eq (k.succ.mul (Nat.binomial (i.add k.succ) k.succ))
      (i.succ.mul (Nat.binomial (i.succ.add k) k)) :=
  let f := fun i k : Nat => Nat.binomial (i.add k) k
  have pascal (i k : Nat) : Eq (f i.succ k.succ) ((f i.succ k).add (f i k.succ)) :=
    congrArg (fun t => (f i.succ k).add (Nat.binomial t k.succ)) (Nat.succ_add i k)
  have right (i : Nat) : Eq (f i Nat.zero) Nat.zero.succ := Nat.binomial_zero_right i
  have left (k : Nat) : Eq (f Nat.zero k) Nat.zero.succ :=
    (congrArg (fun t => Nat.binomial t k) (Nat.zero_add k)).trans (Nat.binomial_self k)
  have first (i : Nat) : Eq (f i Nat.zero.succ) i.succ :=
    Nat.rec (motive := fun i => Eq (f i Nat.zero.succ) i.succ) (left Nat.zero.succ)
      (fun i ih => (pascal i Nat.zero).trans ((Eq.map₂ Nat.add (right i.succ) ih).trans
        (Nat.add_comm Nat.zero.succ i.succ))) i
  have step (i k A B C : Nat) (hB : Eq (k.succ.succ.mul B) (i.succ.mul A))
      (hC : Eq (k.succ.mul A) (i.succ.succ.mul C)) :
      Eq (k.succ.succ.mul (A.add B)) (i.succ.succ.mul (C.add A)) :=
    (Nat.mul_add _ A B).trans ((Eq.map₂ Nat.add (Nat.succ_mul k.succ A) hB).trans
      ((Nat.add_assoc _ A _).trans ((Eq.map₂ Nat.add hC
        ((Nat.add_comm A _).trans (Nat.succ_mul i.succ A).symm)).trans
          (Nat.mul_add _ C A).symm)))
  Nat.rec (motive := fun i => ∀ k, Eq (k.succ.mul (f i k.succ)) (i.succ.mul (f i.succ k)))
    (fun k => Nat.rec (motive := fun k =>
        Eq (k.succ.mul (f Nat.zero k.succ)) (Nat.zero.succ.mul (f Nat.zero.succ k))) rfl
      (fun k ih =>
        have a : Eq (k.succ.succ.mul (f Nat.zero k.succ.succ)) k.succ.succ :=
          (congrArg (Nat.mul k.succ.succ) (left k.succ.succ)).trans (Nat.mul_one _)
        have b : Eq (f Nat.zero.succ k) k.succ :=
          (Nat.one_mul _).symm.trans (ih.symm.trans
            ((congrArg (Nat.mul k.succ) (left k.succ)).trans (Nat.mul_one _)))
        a.trans ((Nat.one_mul _).trans ((pascal Nat.zero k).trans
          (Eq.map₂ Nat.add b (left k.succ)))).symm) k)
    (fun i ih k => Nat.rec (motive := fun k =>
        Eq (k.succ.mul (f i.succ k.succ)) (i.succ.succ.mul (f i.succ.succ k)))
      ((Nat.one_mul _).trans ((first i.succ).trans
        ((congrArg (Nat.mul i.succ.succ) (right i.succ.succ)).trans (Nat.mul_one _)).symm))
      (fun k ihk => (congrArg (Nat.mul k.succ.succ) (pascal i k.succ)).trans
        ((step i k (f i.succ k.succ) (f i k.succ.succ) (f i.succ.succ k) (ih k.succ) ihk).trans
          (congrArg (Nat.mul i.succ.succ) (pascal i.succ k)).symm)) k) i k

/-- The derivative of the divided-power derivative of order `k` is `k + 1` times the one of order
`k + 1`. -/
theorem derivativeAt_hasse (k : Nat) (p : List FiniteRatio) (y : FiniteRatio) :
    Equivalent (derivativeAt Nat.zero.succ (hasse ratios k p) y)
      ((natDiv k.succ Nat.one).mul (derivativeAt k.succ p y)) :=
  have twice (a b c d : Nat) {u : FiniteRatio} (e : Eq (a.mul b) (c.mul d)) :
      Equivalent (ratios.nsmul a (ratios.nsmul b u)) ((natDiv c Nat.one).mul (ratios.nsmul d u)) :=
    have join (a b : Nat) : Equivalent ((natDiv a Nat.one).mul (ratios.nsmul b u))
        ((natDiv (a.mul b) Nat.one).mul u) :=
      equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _) (nsmul_eq b u))
        (equivalent_trans (equivalent_symm (ratiosLaws.mul_assoc _ _ _))
          (FiniteRatio.mul_congr (FiniteRatio.natDiv_mul a b Nat.zero_lt_one Nat.zero_lt_one)
            (equivalent_refl u)))
    equivalent_trans (nsmul_eq a _) (equivalent_trans (join a b)
      (Eq.subst (motive := fun t => Equivalent ((natDiv t Nat.one).mul u)
        ((natDiv c Nat.one).mul (ratios.nsmul d u))) e.symm (equivalent_symm (join c d))))
  have one_right (n : Nat) : Eq (Nat.binomial n Nat.zero.succ) n :=
    Nat.rec (motive := fun n => Eq (Nat.binomial n Nat.zero.succ) n) rfl
      (fun n ih => (Eq.map₂ Nat.add (Nat.binomial_zero_right n) ih).trans
        (Nat.add_comm Nat.zero.succ n)) n
  have shift (i : Nat) : Eq (i.succ.add k) (i.add k.succ) := Nat.succ_add i k
  equivalent_trans (CoeffList.aeval_congr ratiosLaws ratiosLaws (ratios.isHom_id ratiosLaws)
      (q := CoeffList.smul ratios (natDiv k.succ Nat.one) (hasse ratios k.succ p))
      (fun i => equivalent_trans (coeff_hasse ratiosLaws Nat.zero.succ (hasse ratios k p) i)
        (equivalent_trans (ratiosLaws.nsmul_congr _ (coeff_hasse ratiosLaws k p i.succ))
          (equivalent_symm (equivalent_trans (CoeffList.coeff_smul ratiosLaws _ _ i)
            (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _)
                (coeff_hasse ratiosLaws k.succ p i))
              (equivalent_symm (Eq.subst (motive := fun t => Equivalent
                  (ratios.nsmul (Nat.binomial i.succ Nat.zero.succ)
                    (ratios.nsmul (Nat.binomial (i.succ.add k) k) (coeff ratios p t)))
                  ((natDiv k.succ Nat.one).mul (ratios.nsmul (Nat.binomial (i.add k.succ) k.succ)
                    (coeff ratios p (i.add k.succ))))) (shift i).symm
                (twice _ _ _ _ ((congrArg (fun t => Nat.mul t (Nat.binomial (i.succ.add k) k))
                  (one_right i.succ)).trans (succ_mul_binomial i k).symm)))))))))
      (equivalent_refl y))
    (CoeffList.aeval_smul ratiosLaws (ratios.isHom_id ratiosLaws) _ _ y)

/-- The value of Horner's interval scheme at a rational point is the value of the polynomial. -/
theorem horner_point (p : List FiniteRatio) (x : FiniteRatio) :
    Same (horner p (point x)) (point (value p x)) :=
  List.rec (motive := fun p => Same (horner p (point x)) (point (value p x))) (same_refl _)
    (fun _ _ ih => RatioInterval.add_congr (same_refl _)
      (same_trans (RatioInterval.mul_congr (same_refl _) ih) (point_mul_point _ _))) p

namespace StreamExtension

variable {D : RatioInterval}

/-- The divided-power derivatives of the polynomial `p` as stream extensions. The function of order
zero is `p` itself. -/
def polynomials (p : List FiniteRatio) (D : RatioInterval) (k : Nat) : StreamExtension D :=
  ofExtension (polynomialExtension (hasse ratios k p) D)

/-- The divided-power derivatives of a polynomial are its divided derivatives on every interval. -/
theorem dividedDerivatives_polynomials (p : List FiniteRatio) (n : Nat) (K : RatioInterval) :
    DividedDerivatives (polynomials p D) n K :=
  fun k _ x y _ _ _ =>
    let q := hasse ratios k p
    let I : RatioInterval := ⟨x, y⟩
    have back : Equivalent (x.add (y.sub x)) y :=
      prove rationalRing rationalRingLaws (.cons x (.cons y (Variables.nil rationalRing)))
        (.add e0 (.sub e1 e0)) e1 rfl
    have step : Mem ((RatioPolynomial.value q (x.add (y.sub x))).sub
        (RatioPolynomial.value q x)) ((point (y.sub x)).mul
          ((point (natDiv k.succ Nat.one)).mul (horner (hasse ratios k.succ p) I))) :=
      RatioPolynomial.increment_mem q (fun z hz => RatioInterval.mem_congr
        (equivalent_symm (derivativeAt_hasse k p z)) (RatioInterval.mem_mul
          (RatioInterval.mem_point _) (RatioPolynomial.value_mem_horner (hasse ratios k.succ p)
            (RatioInterval.mem_of_same (I := ⟨x, x.add (y.sub x)⟩)
              (And.intro (equivalent_refl x) back) hz))))
    have moved : Equivalent ((RatioPolynomial.value q (x.add (y.sub x))).sub
        (RatioPolynomial.value q x))
        ((RatioPolynomial.value q y).sub (RatioPolynomial.value q x)) :=
      FiniteRatio.add_congr (RatioPolynomial.value_congr q back) (equivalent_refl _)
    have oy := RatioPolynomial.ordered_horner q (point y)
    have ox := (RatioInterval.ordered_neg_iff _).mpr (RatioPolynomial.ordered_horner q (point x))
    RatioInterval.overlap_of_mem (RatioInterval.ordered_add oy ox) (RatioInterval.ordered_mul _ _)
      (RatioInterval.mem_add_of_ordered oy ox
        (RatioPolynomial.value_mem_horner q (RatioInterval.mem_point y))
        (RatioInterval.mem_neg_iff.mpr
          (RatioPolynomial.value_mem_horner q (RatioInterval.mem_point x))))
      (RatioInterval.mem_congr moved step)

/-- For a polynomial the error of the Taylor polynomial as a stream function is the rational error
at every level. -/
theorem taylorError_polynomials (p : List FiniteRatio) (n : Nat) (x h : FiniteRatio) (m : Nat) :
    Same (taylorError (polynomials p D) n x h m) (point (error n p x h)) :=
  have sums : Same (taylorSum (polynomials p D) n m (point x) (point h))
      (point (RatioPolynomial.taylorSum n p x h)) :=
    Nat.rec (motive := fun n => Same (taylorSum (polynomials p D) n m (point x) (point h))
        (point (RatioPolynomial.taylorSum n p x h))) (same_refl _)
      (fun k ih => RatioInterval.add_congr ih (same_trans (RatioInterval.mul_congr
        (horner_point (hasse ratios k p) x) (intervalPow_point h k)) (point_mul_point _ _))) n
  RatioInterval.add_congr (same_trans (horner_point (hasse ratios Nat.zero p) (x.add h))
      (RatioInterval.Sequence.point_congr (RatioPolynomial.derivativeAt_zero p (x.add h))))
    (RatioInterval.neg_congr sums)

/-- The Taylor formula for stream functions contains the formula for polynomials: if the
divided-power derivative of order `n` lies in `J` at every rational point between `x` and `x + h`,
then the rational error lies in `h ^ n J`. The endpoints of `J` may be in any order. -/
theorem error_mem_of_stream (n : Nat) (p : List FiniteRatio) {x h : FiniteRatio}
    {J : RatioInterval} (g : ∀ y, Mem y ⟨x, x.add h⟩ → Mem (derivativeAt n p y) J) :
    Mem (error n p x h) ((point (ratios.pow h n)).mul J) :=
  let K : RatioInterval := ⟨FiniteRatio.min x (x.add h), FiniteRatio.max x (x.add h)⟩
  let S : RatioInterval := ⟨FiniteRatio.min J.lower J.upper, FiniteRatio.max J.lower J.upper⟩
  have oS : Ordered S := FiniteRatio.le_trans (FiniteRatio.min_le_left _ _)
    (FiniteRatio.le_max_left _ _)
  have meet : Overlap (point (error n p x h)) ((point (ratios.pow h n)).mul S) :=
    RatioInterval.overlap_congr (taylorError_polynomials (D := K) p n x h Nat.zero) (same_refl _)
      (overlap_taylorError n (inside_refl K) (dividedDerivatives_polynomials p n K)
        (RatioInterval.mem_lower ⟨x, x.add h⟩) (RatioInterval.mem_upper ⟨x, x.add h⟩)
        (fun y hy _ => RatioInterval.overlap_of_mem (RatioPolynomial.ordered_horner _ _) oS
          (RatioPolynomial.value_mem_horner (hasse ratios n p) (RatioInterval.mem_point y))
          ((RatioInterval.mem_iff_of_ordered oS).mpr (g y hy))) Nat.zero)
  ((RatioInterval.mul_range _ S _).mp (And.intro meet.right meet.left)).elim fun _ hc =>
    hc.elim fun _ hq => RatioInterval.mem_congr (equivalent_symm hq.right.right)
      (RatioInterval.mem_mul hq.left ((RatioInterval.mem_iff_of_ordered oS).mp hq.right.left))

end StreamExtension

end Omega.Integral
