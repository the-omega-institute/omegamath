/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Recurrence

/-!
Omega original.

Orthogonal polynomials of a linear function `φ` on the polynomials with rational coefficients.
Starting with `p 0 = 1`, the coefficients `a k = φ (X p k p k) / φ (p k p k)` and
`b k = φ (p k p k) / φ (p (k - 1) p (k - 1))` are computed along with the chain
`p (k + 1) = (X - a k) p k - b k p (k - 1)`. As long as the numbers `φ (p k p k)` are not zero,
`φ (p k g) = 0` for every polynomial `g` of a smaller degree.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open CoeffList (Same coeff C linear IsMonic)
open FiniteRatio (Equivalent zero one equivalent_refl equivalent_symm equivalent_trans)
open Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5)

/-! ### Linear functions of polynomials -/

/-- The function `φ` of polynomials is linear. -/
structure IsLinear (φ : List FiniteRatio → FiniteRatio) : Prop where
  congr : ∀ {p q}, Same ratios p q → Equivalent (φ p) (φ q)
  add : ∀ p q, Equivalent (φ (polynomials.add p q)) ((φ p).add (φ q))
  scale : ∀ c p, Equivalent (φ (polynomials.mul (C c) p)) (c.mul (φ p))

/-- All coefficients of the polynomial `g` from the index `k` on are zero. -/
def DegreeBelow (g : List FiniteRatio) (k : Nat) : Prop :=
  ∀ j, Nat.le k j → Equivalent (coeff ratios g j) zero

/-- The product of a polynomial with `X`. -/
def timesX (g : List FiniteRatio) : List FiniteRatio :=
  polynomials.mul (linear rationalRing zero) g

/-- The coefficients of `X g` are those of `g`, moved by one place. -/
theorem coeff_timesX_succ (g : List FiniteRatio) (k : Nat) :
    Equivalent (coeff ratios (timesX g) k.succ) (coeff ratios g k) :=
  let l := rationalRingLaws
  l.trans (CoeffList.coeff_linear_mul_succ l zero g k)
    (prove rationalRing l (.cons (coeff ratios g k) (.cons (coeff ratios g k.succ)
      (.nil rationalRing))) (e0.sub (Expr.zero.mul e1)) e0 rfl)

/-- The constant coefficient of `X g` is zero. -/
theorem coeff_timesX_zero (g : List FiniteRatio) :
    Equivalent (coeff ratios (timesX g) Nat.zero) zero :=
  let l := rationalRingLaws
  l.trans (CoeffList.coeff_linear_mul_zero l zero g)
    (prove rationalRing l (.cons (coeff ratios g Nat.zero) (.nil rationalRing))
      (Expr.zero.mul e0).neg .zero rfl)

/-- Multiplication by `X` raises the bound for the degree by one. -/
theorem DegreeBelow.timesX {g : List FiniteRatio} {k : Nat} (h : DegreeBelow g k) :
    DegreeBelow (timesX g) k.succ := fun j =>
  Nat.casesOn (motive := fun j => Nat.le k.succ j →
      Equivalent (coeff ratios (RatioPolynomial.timesX g) j) zero) j
    (fun l => False.elim (Nat.not_succ_le_zero k l))
    (fun j l => equivalent_trans (coeff_timesX_succ g j) (h j (Nat.le_of_succ_le_succ l)))

/-- Subtracting the right multiple of a monic polynomial of degree `k` removes the coefficient with
the index `k`. -/
theorem DegreeBelow.sub_leading {g p : List FiniteRatio} {k : Nat} (h : DegreeBelow g k.succ)
    (hp : IsMonic rationalRing p k) : DegreeBelow
      (polynomials.sub g (polynomials.mul (C (coeff ratios g k)) p)) k :=
  let l := rationalRingLaws
  let c := coeff ratios g k
  fun j hj =>
    have read : Equivalent (coeff ratios (polynomials.sub g (polynomials.mul (C c) p)) j)
        ((coeff ratios g j).sub (c.mul (coeff ratios p j))) :=
      l.trans (CoeffList.coeff_sub l g _ j) (l.sub_congr (l.refl _)
        (l.trans (l.symm (CoeffList.smul_eqv ratiosLaws c p j))
          (CoeffList.coeff_smul ratiosLaws c p j)))
    l.trans read ((Nat.eq_or_lt_of_le hj).elim
      (fun e => Eq.subst (motive := fun j => Equivalent
          ((coeff ratios g j).sub (c.mul (coeff ratios p j))) zero) e
        (l.trans (l.sub_congr (l.refl c) (l.trans (l.mul_congr (l.refl c) hp.top) (l.mul_one c)))
          (l.add_neg c)))
      (fun l' => l.trans (l.sub_congr (h j l') (l.trans (l.mul_congr (l.refl c) (hp.above j l'))
        (l.mul_zero c))) (l.add_neg zero)))

namespace IsLinear

variable {φ : List FiniteRatio → FiniteRatio} (hφ : IsLinear φ)
include hφ

/-- A linear function of a difference. -/
theorem sub (p q : List FiniteRatio) :
    Equivalent (φ (polynomials.sub p q)) ((φ p).sub (φ q)) :=
  let l := rationalRingLaws
  have whole : Equivalent ((φ (polynomials.sub p q)).add (φ q)) (φ p) :=
    l.trans (l.symm (hφ.add _ q)) (hφ.congr (prove polynomials polynomialsLaws
      (.cons p (.cons q (.nil polynomials))) ((e0.sub e1).add e1) e0 rfl))
  l.trans (prove rationalRing l (.cons (φ (polynomials.sub p q)) (.cons (φ q)
    (.nil rationalRing))) e0 ((e0.add e1).sub e1) rfl) (l.sub_congr whole (l.refl _))

/-- A linear function is zero at a polynomial that equals zero. -/
theorem of_zero {p : List FiniteRatio} (h : Same ratios p List.nil) : Equivalent (φ p) zero :=
  let l := rationalRingLaws
  l.trans (hφ.congr (polynomialsLaws.trans h (polynomialsLaws.symm
      (polynomialsLaws.trans (polynomialsLaws.zero_mul List.nil) (CoeffList.C_zero ratiosLaws)))))
    (l.trans (hφ.scale zero List.nil) (l.zero_mul _))

/-- The value at `f g` splits when a multiple of `p` is split off from `g`. -/
theorem split (f g p : List FiniteRatio) (c : FiniteRatio) :
    Equivalent (φ (polynomials.mul f g))
      ((φ (polynomials.mul f (polynomials.sub g (polynomials.mul (C c) p)))).add
        (c.mul (φ (polynomials.mul f p)))) :=
  let l := rationalRingLaws
  l.trans (hφ.congr (prove polynomials polynomialsLaws (.cons f (.cons g (.cons p (.cons (C c)
      (.nil polynomials))))) (e0.mul e1)
        ((e0.mul (e1.sub (e3.mul e2))).add (e3.mul (e0.mul e2))) rfl))
    (l.trans (hφ.add _ _) (l.add_congr (l.refl _) (hφ.scale c _)))

/-- The value at a product with the next member of a chain. -/
theorem recurrence (c d : FiniteRatio) (q p g : List FiniteRatio) :
    Equivalent (φ (polynomials.mul (recurrence c d q p) g))
      (((φ (polynomials.mul p (timesX g))).sub (c.mul (φ (polynomials.mul p g)))).sub
        (d.mul (φ (polynomials.mul q g)))) :=
  let l := rationalRingLaws
  let P := polynomialsLaws
  let X := linear rationalRing zero
  have factor : Same ratios (linear rationalRing c) (polynomials.sub X (C c)) := fun k =>
    Nat.casesOn (motive := fun k => Equivalent (coeff ratios (linear rationalRing c) k)
        (coeff ratios (polynomials.sub X (C c)) k)) k
      (prove rationalRing l (.cons c (.nil rationalRing)) e0.neg (Expr.zero.neg.add e0.neg) rfl)
      (fun _ => equivalent_refl _)
  l.trans (hφ.congr (P.trans (P.mul_congr (P.sub_congr (P.mul_congr factor (P.refl p))
        (P.refl _)) (P.refl g))
      (prove polynomials P (.cons X (.cons (C c) (.cons (C d) (.cons q (.cons p (.cons g
          (.nil polynomials)))))))
        ((((e0.sub e1).mul e4).sub (e2.mul e3)).mul e5)
        (((e4.mul (e0.mul e5)).sub (e1.mul (e4.mul e5))).sub (e2.mul (e3.mul e5))) rfl)))
    (l.trans (hφ.sub _ _) (l.sub_congr
      (l.trans (hφ.sub _ _) (l.sub_congr (l.refl _) (hφ.scale c _))) (hφ.scale d _)))

end IsLinear

/-! ### The orthogonal chain -/

/-- The coefficient `φ (X p p) / φ (p p)`. -/
def orthogonalA (φ : List FiniteRatio → FiniteRatio) (s : Prod (List FiniteRatio)
    (List FiniteRatio)) : FiniteRatio :=
  (φ (polynomials.mul s.snd (timesX s.snd))).mul (φ (polynomials.mul s.snd s.snd)).inv

/-- The coefficient `φ (p p) / φ (q q)`, where `q` is the member before `p`. -/
def orthogonalB (φ : List FiniteRatio → FiniteRatio) (s : Prod (List FiniteRatio)
    (List FiniteRatio)) : FiniteRatio :=
  (φ (polynomials.mul s.snd s.snd)).mul (φ (polynomials.mul s.fst s.fst)).inv

/-- Two neighbouring members of the orthogonal chain of `φ`, starting with zero and one. -/
def orthogonalPair (φ : List FiniteRatio → FiniteRatio) (k : Nat) :
    Prod (List FiniteRatio) (List FiniteRatio) :=
  Nat.rec (motive := fun _ => Prod (List FiniteRatio) (List FiniteRatio))
    (Prod.mk List.nil polynomials.one)
    (fun _ s => Prod.mk s.snd (recurrence (orthogonalA φ s) (orthogonalB φ s) s.fst s.snd)) k

/-- The member with the index `k` of the orthogonal chain of `φ`, a monic polynomial of degree
`k`. -/
def orthogonal (φ : List FiniteRatio → FiniteRatio) (k : Nat) : List FiniteRatio :=
  (orthogonalPair φ k).snd

/-- The value of `φ` at the square of the member with the index `k`. -/
def orthogonalNorm (φ : List FiniteRatio → FiniteRatio) (k : Nat) : FiniteRatio :=
  φ (polynomials.mul (orthogonal φ k) (orthogonal φ k))

/-- The orthogonal chain is a chain with the coefficients computed on the way. -/
theorem orthogonalPair_eq_chainPair (φ : List FiniteRatio → FiniteRatio) (k : Nat) :
    Eq (orthogonalPair φ k) (chainPair (fun k => orthogonalA φ (orthogonalPair φ k))
      (fun k => orthogonalB φ (orthogonalPair φ k)) k) :=
  Nat.rec (motive := fun k => Eq (orthogonalPair φ k) (chainPair
      (fun k => orthogonalA φ (orthogonalPair φ k))
      (fun k => orthogonalB φ (orthogonalPair φ k)) k)) rfl
    (fun k ih => congrArg (fun s : Prod (List FiniteRatio) (List FiniteRatio) => Prod.mk s.snd
      (recurrence (orthogonalA φ (orthogonalPair φ k)) (orthogonalB φ (orthogonalPair φ k))
        s.fst s.snd)) ih) k

/-- The member with the index `k` is monic of degree `k`, and the one before it has a smaller
degree. -/
theorem isMonic_orthogonalPair (φ : List FiniteRatio → FiniteRatio) (k : Nat) :
    And (IsMonic rationalRing (orthogonal φ k) k) (DegreeBelow (orthogonalPair φ k).fst k) :=
  Eq.subst (motive := fun s : Prod (List FiniteRatio) (List FiniteRatio) =>
      And (IsMonic rationalRing s.snd k) (DegreeBelow s.fst k))
    (orthogonalPair_eq_chainPair φ k).symm (isMonic_chain_and_before _ _ k)

private theorem div_mul {x y : FiniteRatio} (h : Not (Equivalent y zero)) :
    Equivalent ((x.mul y.inv).mul y) x :=
  let l := rationalRingLaws
  l.trans (prove rationalRing l (.cons x (.cons y (.cons y.inv (.nil rationalRing))))
      ((e0.mul e2).mul e1) (e0.mul (e1.mul e2)) rfl)
    (l.trans (l.mul_congr (l.refl x) (FiniteRatio.mul_inv_cancel_of_ne h)) (l.mul_one x))

/-- **Orthogonality.** Let the numbers `φ (p j p j)` with `j < k` be different from zero. Then
`φ (p k g)` is the coefficient of `g` with the index `k` times `φ (p k p k)`, for every polynomial
`g` of degree at most `k`. In particular it is zero when the degree of `g` is smaller than `k`. -/
theorem orthogonal_apply {φ : List FiniteRatio → FiniteRatio} (hφ : IsLinear φ) (k : Nat)
    (h : ∀ j, Nat.lt j k → Not (Equivalent (orthogonalNorm φ j) zero)) {g : List FiniteRatio}
    (hg : DegreeBelow g k.succ) : Equivalent (φ (polynomials.mul (orthogonal φ k) g))
      ((coeff ratios g k).mul (orthogonalNorm φ k)) :=
  let l := rationalRingLaws
  let P := polynomialsLaws
  let p := orthogonal φ
  let q := fun k => (orthogonalPair φ k).fst
  let b := fun k => orthogonalB φ (orthogonalPair φ k)
  let N := orthogonalNorm φ
  have empty : Same ratios (C zero) List.nil := CoeffList.C_zero ratiosLaws
  let Good := fun k => And
    (∀ g, DegreeBelow g k.succ →
      Equivalent (φ (polynomials.mul (p k) g)) ((coeff ratios g k).mul (N k)))
    (∀ g, DegreeBelow g k → Equivalent ((b k).mul (φ (polynomials.mul (q k) g)))
      ((coeff ratios (timesX g) k).mul (N k)))
  have full : ∀ k, (∀ g, DegreeBelow g k → Equivalent (φ (polynomials.mul (p k) g)) zero) →
      ∀ g, DegreeBelow g k.succ →
        Equivalent (φ (polynomials.mul (p k) g)) ((coeff ratios g k).mul (N k)) :=
    fun k low g hg => l.trans (hφ.split (p k) g (p k) (coeff ratios g k))
      (l.trans (l.add_congr (low _ (hg.sub_leading (isMonic_orthogonalPair φ k).left))
        (l.refl _)) (l.zero_add _))
  have all : ∀ k, (∀ j, Nat.lt j k → Not (Equivalent (N j) zero)) → Good k := fun k =>
    Nat.rec (motive := fun k => (∀ j, Nat.lt j k → Not (Equivalent (N j) zero)) → Good k)
      (fun _ => And.intro
        (full Nat.zero (fun g hg =>
          have none : Same ratios g List.nil := fun j => hg j (Nat.zero_le j)
          hφ.of_zero (P.trans (P.mul_congr (P.refl _) (P.trans none (P.symm empty)))
            (P.trans (P.mul_zero _) empty))))
        (fun g _ => l.trans (l.trans (l.mul_congr (l.refl _) (hφ.of_zero
            (P.trans (P.mul_congr (P.symm empty) (P.refl g)) (P.trans (P.zero_mul g) empty))))
            (l.mul_zero _))
          (l.symm (l.trans (l.mul_congr (coeff_timesX_zero g) (l.refl _)) (l.zero_mul _)))))
      (fun k ih h =>
        have hk := ih (fun j l => h j (Nat.le.step l))
        have nk : Not (Equivalent (N k) zero) := h k (Nat.lt_succ_self k)
        have shape := isMonic_orthogonalPair φ k
        let a := orthogonalA φ (orthogonalPair φ k)
        have step : ∀ g, Equivalent (φ (polynomials.mul (p k.succ) g))
            (((φ (polynomials.mul (p k) (timesX g))).sub
              (a.mul (φ (polynomials.mul (p k) g)))).sub
                ((b k).mul (φ (polynomials.mul (q k) g)))) :=
          fun g => hφ.recurrence a (b k) (q k) (p k) g
        have self : Equivalent (φ (polynomials.mul (p k.succ) (p k))) zero :=
          have before : Equivalent (φ (polynomials.mul (q k) (p k))) zero :=
            l.trans (hφ.congr (P.mul_comm (q k) (p k)))
              (l.trans (hk.left (q k) (fun j l => shape.right j (Nat.le_trans (Nat.le_succ k) l)))
                (l.trans (l.mul_congr (shape.right k (Nat.le_refl k)) (l.refl _)) (l.zero_mul _)))
          l.trans (step (p k)) (l.trans (l.sub_congr
              (l.trans (l.sub_congr (l.refl _) (div_mul nk)) (l.add_neg _))
              (l.trans (l.mul_congr (l.refl _) before) (l.mul_zero _))) (l.add_neg zero))
        have lower : ∀ g, DegreeBelow g k →
            Equivalent (φ (polynomials.mul (p k.succ) g)) zero := fun g hg =>
          have middle : Equivalent (a.mul (φ (polynomials.mul (p k) g))) zero :=
            l.trans (l.mul_congr (l.refl a) (l.trans
                (hk.left g (fun j l => hg j (Nat.le_trans (Nat.le_succ k) l)))
                (l.trans (l.mul_congr (hg k (Nat.le_refl k)) (l.refl _)) (l.zero_mul _))))
              (l.mul_zero a)
          l.trans (step g) (l.trans (l.sub_congr
              (l.sub_congr (hk.left (timesX g) hg.timesX) middle) (hk.right g hg))
            (prove rationalRing l (.cons ((coeff ratios (timesX g) k).mul (N k))
              (.nil rationalRing)) ((e0.sub .zero).sub e0) .zero rfl))
        have low : ∀ g, DegreeBelow g k.succ →
            Equivalent (φ (polynomials.mul (p k.succ) g)) zero := fun g hg =>
          l.trans (hφ.split (p k.succ) g (p k) (coeff ratios g k))
            (l.trans (l.add_congr (lower _ (hg.sub_leading shape.left))
              (l.trans (l.mul_congr (l.refl _) self) (l.mul_zero _))) (l.add_zero zero))
        And.intro (full k.succ low) (fun g hg =>
          l.trans (l.mul_congr (l.refl _) (hk.left g hg))
            (l.trans (prove rationalRing l (.cons (N k.succ) (.cons (N k).inv
                (.cons (coeff ratios g k) (.cons (N k) (.nil rationalRing)))))
                ((e0.mul e1).mul (e2.mul e3)) (((e2.mul e0).mul e1).mul e3) rfl)
              (l.trans (div_mul nk) (l.mul_congr (l.symm (coeff_timesX_succ g k)) (l.refl _)))))) k
  (all k h).left g hg

end Omega.RatioPolynomial
