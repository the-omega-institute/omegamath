/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.SignAlternation
public import OmegaMath.Algebra.Semiring.Polynomial.LinearFactors

/-!
Omega original.

Chains of polynomials with rational coefficients: `p 0 = 1`, `p 1 = X - a 0` and
`p (k + 1) = (X - a k) p k - b k p (k - 1)`. Every member is monic of its index as degree. The
expression `p' q - p q'` for two neighbouring members `q` and `p` satisfies a recurrence with a
square, so for positive `b k` it has a positive lower bound at all rational points.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open CoeffList (Same coeff C linear IsMonic)
open FiniteRatio (Le Lt Equivalent zero one equivalent_refl equivalent_symm equivalent_trans)
open Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5)

/-- The polynomial `(X - c) p - d q`. -/
def recurrence (c d : FiniteRatio) (q p : List FiniteRatio) : List FiniteRatio :=
  polynomials.sub (polynomials.mul (linear rationalRing c) p) (polynomials.mul (C d) q)

/-- The members with the indices `k - 1` and `k` of the chain of polynomials with
`p (k + 1) = (X - a k) p k - b k p (k - 1)`, starting with zero and one. -/
def chainPair (a b : Nat → FiniteRatio) (k : Nat) :
    Prod (List FiniteRatio) (List FiniteRatio) :=
  Nat.rec (motive := fun _ => Prod (List FiniteRatio) (List FiniteRatio))
    (Prod.mk List.nil polynomials.one)
    (fun k s => Prod.mk s.snd (recurrence (a k) (b k) s.fst s.snd)) k

/-- The member with the index `k` of the chain of polynomials with the coefficients `a` and `b`. -/
def chain (a b : Nat → FiniteRatio) (k : Nat) : List FiniteRatio := (chainPair a b k).snd

/-- The member before the one with the index `k`, and zero for `k = 0`. -/
def chainBefore (a b : Nat → FiniteRatio) (k : Nat) : List FiniteRatio := (chainPair a b k).fst

/-- The recurrence of the chain. -/
theorem chain_succ (a b : Nat → FiniteRatio) (k : Nat) :
    Eq (chain a b k.succ) (recurrence (a k) (b k) (chainBefore a b k) (chain a b k)) := rfl

/-- The values of `(X - c) p - d q`. -/
theorem value_recurrence (c d : FiniteRatio) (q p : List FiniteRatio) (t : FiniteRatio) :
    Equivalent (value (recurrence c d q p) t)
      (((t.sub c).mul (value p t)).sub (d.mul (value q t))) :=
  let l := rationalRingLaws
  have linear_value : Equivalent (value (linear rationalRing c) t) (t.sub c) :=
    prove rationalRing l (.cons c (.cons t (.nil rationalRing)))
      (e0.neg.add (e1.mul (Expr.one.add (e1.mul .zero)))) (e1.sub e0) rfl
  l.trans (value_add _ _ t) (l.add_congr
    (l.trans (value_mul _ p t) (l.mul_congr linear_value (l.refl _)))
    (l.trans (value_neg _ t) (l.neg_congr (l.trans (value_mul (C d) q t)
      (l.mul_congr (CoeffList.aeval_C ratiosLaws d t) (l.refl _))))))

/-- One step of the recurrence raises the degree by one and keeps the highest coefficient one. -/
theorem isMonic_recurrence (c d : FiniteRatio) {q p : List FiniteRatio} {k : Nat}
    (hp : IsMonic rationalRing p k)
    (hq : ∀ j, Nat.le k j → Equivalent (coeff ratios q j) zero) :
    IsMonic rationalRing (recurrence c d q p) k.succ :=
  let l := rationalRingLaws
  let f := polynomials.mul (linear rationalRing c) p
  have hf : IsMonic rationalRing f k.succ := hp.linear_mul l c
  have lower : ∀ j, Nat.le k j → Equivalent (coeff ratios (polynomials.mul (C d) q) j) zero :=
    fun j hj => l.trans (l.symm (CoeffList.smul_eqv ratiosLaws d q j))
      (l.trans (CoeffList.coeff_smul ratiosLaws d q j)
        (l.trans (l.mul_congr (l.refl d) (hq j hj)) (l.mul_zero d)))
  have all : ∀ j, Nat.le k j → Equivalent (coeff ratios (recurrence c d q p) j)
      (coeff ratios f j) := fun j hj => l.trans (CoeffList.coeff_sub l f _ j)
    (l.trans (l.sub_congr (l.refl _) (lower j hj)) (FiniteRatio.sub_zero _))
  IsMonic.mk (l.trans (all k.succ (Nat.le_succ k)) hf.top)
    (fun j hj => l.trans (all j (Nat.le_trans (Nat.le_succ k) (Nat.le_of_lt hj))) (hf.above j hj))

/-- The member with the index `k` is monic of degree `k`, and the member before it has a smaller
degree. -/
theorem isMonic_chain_and_before (a b : Nat → FiniteRatio) (k : Nat) :
    And (IsMonic rationalRing (chain a b k) k)
      (∀ j, Nat.le k j → Equivalent (coeff ratios (chainBefore a b k) j) zero) :=
  Nat.rec (motive := fun k => And (IsMonic rationalRing (chain a b k) k)
      (∀ j, Nat.le k j → Equivalent (coeff ratios (chainBefore a b k) j) zero))
    (And.intro (IsMonic.one rationalRingLaws) (fun _ _ => equivalent_refl zero))
    (fun k ih => And.intro (isMonic_recurrence (a k) (b k) ih.left ih.right) ih.left.above) k

/-- The member with the index `k` is monic of degree `k`. -/
theorem isMonic_chain (a b : Nat → FiniteRatio) (k : Nat) :
    IsMonic rationalRing (chain a b k) k := (isMonic_chain_and_before a b k).left

/-! ### The Wronskian -/

/-- The polynomial `p' q - p q'`. -/
def wronskian (q p : List FiniteRatio) : List FiniteRatio :=
  polynomials.sub (polynomials.mul (derivative p) q) (polynomials.mul p (derivative q))

/-- The values of `p' q - p q'`. -/
theorem value_wronskian (q p : List FiniteRatio) (t : FiniteRatio) :
    Equivalent (value (wronskian q p) t)
      (((value (derivative p) t).mul (value q t)).sub
        ((value p t).mul (value (derivative q) t))) :=
  let l := rationalRingLaws
  l.trans (value_add _ _ t) (l.add_congr (value_mul _ q t)
    (l.trans (value_neg _ t) (l.neg_congr (value_mul p _ t))))

private theorem derivative_linear (c : FiniteRatio) :
    Same ratios (derivative (linear rationalRing c)) polynomials.one :=
  fun i => equivalent_trans (CoeffList.coeff_derivative ratiosLaws (linear rationalRing c) i)
    (Nat.casesOn (motive := fun i => Equivalent
        (ratios.nsmul i.succ (coeff ratios (linear rationalRing c) i.succ))
        (coeff ratios polynomials.one i)) i
      (rationalRingLaws.trans (rationalRingLaws.add_comm _ _) (rationalRingLaws.add_zero one))
      (fun i => ratiosLaws.nsmul_zero i.succ.succ (equivalent_refl zero)))

private theorem derivative_sub (p q : List FiniteRatio) : Same ratios
    (derivative (polynomials.sub p q)) (polynomials.sub (derivative p) (derivative q)) :=
  let l := polynomialsLaws
  l.trans (CoeffList.derivative_add ratiosLaws p (polynomials.neg q))
    (l.add_congr (l.refl _) (derivative_neg q))

/-- **The recurrence of the Wronskian.** For `r = (X - c) p - d q` one has
`r' p - r p' = p ^ 2 + d (p' q - p q')`. -/
theorem wronskian_recurrence (c d : FiniteRatio) (q p : List FiniteRatio) :
    Same ratios (wronskian p (recurrence c d q p))
      (polynomials.add (polynomials.mul p p) (polynomials.mul (C d) (wronskian q p))) :=
  let l := polynomialsLaws
  let L := linear rationalRing c
  let D := C d
  have slope : Same ratios (derivative (recurrence c d q p))
      (polynomials.sub (polynomials.add (polynomials.mul L (derivative p)) p)
        (polynomials.mul D (derivative q))) :=
    l.trans (derivative_sub (polynomials.mul L p) (polynomials.mul D q))
      (l.sub_congr
        (l.trans (CoeffList.derivative_mul ratiosLaws L p) (l.add_congr (l.refl _)
          (l.trans (l.mul_congr (derivative_linear c) (l.refl p)) (l.one_mul p))))
        (l.trans (CoeffList.derivative_mul ratiosLaws D q) (l.trans (l.add_congr (l.refl _)
            (l.trans (l.mul_congr (l.trans (CoeffList.derivative_C ratiosLaws d)
              (l.symm (CoeffList.C_zero ratiosLaws))) (l.refl q)) (l.zero_mul q)))
          (l.add_zero _))))
  l.trans (l.sub_congr (l.mul_congr slope (l.refl p)) (l.refl _))
    (prove polynomials l (.cons L (.cons D (.cons p (.cons q (.cons (derivative p)
        (.cons (derivative q) (.nil polynomials)))))))
      (((((e0.mul e4).add e2).sub (e1.mul e5)).mul e2).sub
        (((e0.mul e2).sub (e1.mul e3)).mul e4))
      ((e2.mul e2).add (e1.mul ((e4.mul e3).sub (e2.mul e5)))) rfl)

/-- The values of the Wronskian after one step of the recurrence. -/
theorem value_wronskian_recurrence (c d : FiniteRatio) (q p : List FiniteRatio)
    (t : FiniteRatio) : Equivalent (value (wronskian p (recurrence c d q p)) t)
      (((value p t).mul (value p t)).add (d.mul (value (wronskian q p) t))) :=
  let l := rationalRingLaws
  l.trans (value_same (wronskian_recurrence c d q p) t) (l.trans (value_add _ _ t)
    (l.add_congr (value_mul p p t) (l.trans (value_mul (C d) _ t)
      (l.mul_congr (CoeffList.aeval_C ratiosLaws d t) (l.refl _)))))

/-- A function of rational numbers has a positive lower bound. -/
def BoundedBelow (f : FiniteRatio → FiniteRatio) : Prop :=
  Exists (fun c => And (Lt zero c) (∀ t, Le c (f t)))

private theorem square_nonneg (x : FiniteRatio) : Le zero (x.mul x) :=
  (FiniteRatio.le_total zero x).elim (fun h => FiniteRatio.mul_nonneg h h) (fun h =>
    FiniteRatio.le_congr (equivalent_refl zero)
      (prove rationalRing rationalRingLaws (.cons x (.nil rationalRing)) (e0.neg.mul e0.neg)
        (e0.mul e0) rfl)
      (FiniteRatio.mul_nonneg (FiniteRatio.neg_nonneg h) (FiniteRatio.neg_nonneg h)))

/-- If `b 1, ..., b k` are positive, then `p' q - p q'` has a positive lower bound at all rational
points, where `q` and `p` are the members of the chain with the indices `k` and `k + 1`. -/
theorem boundedBelow_wronskian_chain (a b : Nat → FiniteRatio) (k : Nat)
    (h : ∀ j, Nat.lt j k → Lt zero (b j.succ)) :
    BoundedBelow (value (wronskian (chain a b k) (chain a b k.succ))) :=
  let l := rationalRingLaws
  Nat.rec (motive := fun k => (∀ j, Nat.lt j k → Lt zero (b j.succ)) →
      BoundedBelow (value (wronskian (chain a b k) (chain a b k.succ))))
    (fun _ => Exists.intro one (And.intro FiniteRatio.zero_lt_one (fun t =>
      FiniteRatio.ge_of_equivalent (l.trans
        (value_wronskian_recurrence (a Nat.zero) (b Nat.zero) List.nil polynomials.one t)
        (l.trans (l.add_congr (l.mul_congr (value_one t) (value_one t))
            (l.mul_congr (l.refl _) (l.trans (value_wronskian List.nil polynomials.one t)
              (l.sub_congr (l.mul_zero _) (l.mul_zero _)))))
          (prove rationalRing l (.cons (b Nat.zero) (.nil rationalRing))
            ((Expr.one.mul .one).add (e0.mul (Expr.zero.sub .zero))) .one rfl))))))
    (fun k ih h => (ih (fun j hj => h j (Nat.le.step hj))).elim (fun c hc =>
      Exists.intro ((b k.succ).mul c) (And.intro
        (FiniteRatio.mul_pos (h k (Nat.le_refl _)) hc.left) (fun t =>
          FiniteRatio.le_congr (l.zero_add _) (l.symm (value_wronskian_recurrence (a k.succ)
              (b k.succ) (chain a b k) (chain a b k.succ) t))
            (FiniteRatio.add_le_add (square_nonneg _)
              (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.le_of_lt (h k (Nat.le_refl _)))
                (hc.right t))))))) k h

end Omega.RatioPolynomial
