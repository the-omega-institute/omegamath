/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.PolynomialError.Monotone
public import OmegaMath.Arithmetic.RatioInterval.Product

/-!
Omega original.

The error of a Taylor polynomial at a finite rational step. If the divided-power derivative of
order `n` lies in a rational interval at every rational point between `x` and `x + h`, so does the
error of the Taylor polynomial with terms below degree `n`, divided by `h ^ n`. This holds for
steps of either sign and for `h = 0`. No intermediate point is claimed to exist.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3)
open FiniteRatio (Le Lt Equivalent zero one min max)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open CoeffList (coeff hasse taylor drop smul monomial)
open RatioInterval (Mem Same Inside Ordered point mem_iff)

/-- The polynomial `c p + m X ^ n`. -/
private def affine (n : Nat) (c m : FiniteRatio) (p : List FiniteRatio) : List FiniteRatio :=
  CoeffList.add ratios (smul ratios c p) (monomial ratios n m)

private theorem nonneg_neg_mul_iff {c d : FiniteRatio} (hc : Lt c zero)
    (h : Le zero ((c.neg).mul d)) : Le zero d :=
  FiniteRatio.le_of_mul_le_mul_left (FiniteRatio.neg_pos_of_neg hc)
    (FiniteRatio.le_congr (equivalent_symm (FiniteRatio.mul_zero c.neg)) (equivalent_refl _) h)

/-- A polynomial in the step whose derivative of order `n` is nonnegative between zero and `h`
has a nonnegative value at `h` after its terms below degree `n` are removed and the rest is
divided by `h ^ n`. -/
private theorem nonneg_drop (n : Nat) : ∀ (p : List FiniteRatio) (h : FiniteRatio),
    (∀ s, Mem s ⟨zero, h⟩ → Le zero (derivative n p s)) → Le zero (value (drop n p) h) :=
  Nat.rec (motive := fun n => ∀ (p : List FiniteRatio) (h : FiniteRatio),
      (∀ s, Mem s ⟨zero, h⟩ → Le zero (derivative n p s)) → Le zero (value (drop n p) h))
    (fun p h hyp => FiniteRatio.le_congr (equivalent_refl zero) (derivative_zero p h)
      (hyp h (RatioInterval.mem_upper ⟨zero, h⟩)))
    (fun n ih p h hyp =>
      let t := coeff ratios p n
      let rest := value (drop n.succ p) h
      have split : Equivalent (value (drop n p) h) (t.add (h.mul rest)) :=
        CoeffList.eval_drop ratiosLaws n p h
      have start (k : Nat) : Equivalent (derivative k p zero) (coeff ratios p k) :=
        equivalent_trans
          (CoeffList.eval_of_zero ratiosLaws (hasse ratios k p) (equivalent_refl zero))
          (equivalent_trans (CoeffList.coeff_hasse ratiosLaws k p Nat.zero)
            (ratiosLaws.trans
              (ratiosLaws.of_eq (congrArg (fun i => ratios.nsmul (Nat.binomial i k)
                (coeff ratios p i)) (Nat.zero_add k)))
              (ratiosLaws.trans
                (ratiosLaws.of_eq (congrArg (fun b => ratios.nsmul b (coeff ratios p k))
                  (Nat.binomial_self k)))
                (ratiosLaws.zero_add (coeff ratios p k)))))
      have use (c m : FiniteRatio)
          (g : ∀ s, Mem s ⟨zero, h⟩ → Le zero ((c.mul (derivative n p s)).add m)) :
          Le zero ((c.mul (t.add (h.mul rest))).add m) :=
        FiniteRatio.le_congr (equivalent_refl zero)
          (equivalent_trans (CoeffList.eval_drop_affine ratiosLaws n c m p h)
            (FiniteRatio.add_congr (FiniteRatio.mul_congr (equivalent_refl c) split)
              (equivalent_refl m)))
          (ih (affine n c m p) h (fun s hs => FiniteRatio.le_congr (equivalent_refl zero)
            (equivalent_symm (CoeffList.eval_hasse_affine ratiosLaws n c m p s)) (g s hs)))
      (FiniteRatio.lt_or_le zero h).elim
        (fun pos =>
          have bound (s : FiniteRatio) (hs : Mem s ⟨zero, h⟩) :
              Le zero ((one.mul (derivative n p s)).add t.neg) :=
            have inside := (RatioInterval.mem_iff_of_ordered (I := ⟨zero, h⟩)
              (FiniteRatio.le_of_lt pos)).mp hs
            FiniteRatio.le_congr (equivalent_refl zero)
              (FiniteRatio.add_congr (equivalent_symm (rationalRingLaws.one_mul _))
                (equivalent_refl t.neg))
              (FiniteRatio.sub_nonneg_iff.mpr (FiniteRatio.le_congr (start n) (equivalent_refl _)
                (derivative_le_derivative n p inside.left (fun y h0 h1 => hyp y
                  (mem_iff.mpr (Or.inl (And.intro h0 (FiniteRatio.le_trans h1 inside.right))))))))
          FiniteRatio.le_of_mul_le_mul_left pos
            (FiniteRatio.le_congr (equivalent_symm (FiniteRatio.mul_zero h))
              (prove rationalRing rationalRingLaws
                (.cons t (.cons h (.cons rest (Variables.nil rationalRing))))
                (.add (.mul .one (.add e0 (.mul e1 e2))) (.neg e0)) (.mul e1 e2) rfl)
              (use one t.neg bound)))
        (fun nonpos => (FiniteRatio.equivalent_or_lt_of_le nonpos).elim
          (fun flat => FiniteRatio.le_congr (equivalent_refl zero)
            (equivalent_trans (start n.succ) (equivalent_symm
              (equivalent_trans (CoeffList.eval_drop ratiosLaws n.succ p h)
                (ratiosLaws.add_of_right_zero _ (ratiosLaws.mul_of_left_zero flat _)))))
            (hyp zero (RatioInterval.mem_lower ⟨zero, h⟩)))
          (fun neg =>
            have bound (s : FiniteRatio) (hs : Mem s ⟨zero, h⟩) :
                Le zero ((one.neg.mul (derivative n p s)).add t) :=
              have inside : And (Le h s) (Le s zero) := (mem_iff.mp hs).elim
                (fun up => And.intro
                  (FiniteRatio.le_trans nonpos up.left) (FiniteRatio.le_trans up.right nonpos))
                (fun down => down)
              FiniteRatio.le_congr (equivalent_refl zero)
                (prove rationalRing rationalRingLaws
                  (.cons t (.cons (derivative n p s) (Variables.nil rationalRing)))
                  (.sub e0 e1) (.add (.mul (.neg .one) e1) e0) rfl)
                (FiniteRatio.sub_nonneg_iff.mpr (FiniteRatio.le_congr (equivalent_refl _) (start n)
                  (derivative_le_derivative n p inside.right (fun y h0 h1 => hyp y
                    (mem_iff.mpr (Or.inr (And.intro (FiniteRatio.le_trans inside.left h0) h1)))))))
            nonneg_neg_mul_iff neg
              (FiniteRatio.le_congr (equivalent_refl zero)
                (prove rationalRing rationalRingLaws
                  (.cons t (.cons h (.cons rest (Variables.nil rationalRing))))
                  (.add (.mul (.neg .one) (.add e0 (.mul e1 e2))) e0) (.mul (.neg e1) e2) rfl)
                (use one.neg t bound))))) n

/-- Moving by `x` carries the points between zero and `h` to points between `x` and `x + h`. -/
private theorem mem_add {x h s : FiniteRatio} (hs : Mem s ⟨zero, h⟩) :
    Mem (x.add s) ⟨x, x.add h⟩ :=
  have base := rationalRingLaws.add_zero x
  mem_iff.mpr ((mem_iff.mp hs).elim
    (fun up => Or.inl (And.intro
      (FiniteRatio.le_congr base (equivalent_refl _) (FiniteRatio.add_le_add_left up.left x))
      (FiniteRatio.add_le_add_left up.right x)))
    (fun down => Or.inr (And.intro (FiniteRatio.add_le_add_left down.left x)
      (FiniteRatio.le_congr (equivalent_refl _) base
        (FiniteRatio.add_le_add_left down.right x)))))

private theorem affine_nonneg (n : Nat) (p : List FiniteRatio) {x h : FiniteRatio}
    (c m : FiniteRatio)
    (g : ∀ y, Mem y ⟨x, x.add h⟩ → Le zero ((c.mul (derivative n p y)).add m)) :
    Le zero ((c.mul (quotient n p x h)).add m) :=
  let T := taylor ratios (fun a => a) x p
  FiniteRatio.le_congr (equivalent_refl zero) (CoeffList.eval_drop_affine ratiosLaws n c m T h)
    (nonneg_drop n (affine n c m T) h (fun s hs => FiniteRatio.le_congr (equivalent_refl zero)
      (equivalent_symm (equivalent_trans (CoeffList.eval_hasse_affine ratiosLaws n c m T s)
        (FiniteRatio.add_congr (FiniteRatio.mul_congr (equivalent_refl c)
          (derivative_add n p x s)) (equivalent_refl m))))
      (g (x.add s) (mem_add hs))))

/-- A lower bound of the derivative of order `n` at the rational points between `x` and `x + h` is
a lower bound of the Taylor quotient of order `n`. -/
theorem le_quotient (n : Nat) (p : List FiniteRatio) {x h m : FiniteRatio}
    (g : ∀ y, Mem y ⟨x, x.add h⟩ → Le m (derivative n p y)) : Le m (quotient n p x h) :=
  have form (d : FiniteRatio) : Equivalent ((one.mul d).add m.neg) (d.sub m) :=
    FiniteRatio.add_congr (rationalRingLaws.one_mul d) (equivalent_refl m.neg)
  FiniteRatio.sub_nonneg_iff.mp (FiniteRatio.le_congr (equivalent_refl zero) (form _)
    (affine_nonneg n p one m.neg (fun y hy => FiniteRatio.le_congr (equivalent_refl zero)
      (equivalent_symm (form _)) (FiniteRatio.sub_nonneg_iff.mpr (g y hy)))))

/-- An upper bound of the derivative of order `n` at the rational points between `x` and `x + h` is
an upper bound of the Taylor quotient of order `n`. -/
theorem quotient_le (n : Nat) (p : List FiniteRatio) {x h m : FiniteRatio}
    (g : ∀ y, Mem y ⟨x, x.add h⟩ → Le (derivative n p y) m) : Le (quotient n p x h) m :=
  have form (d : FiniteRatio) : Equivalent ((one.neg.mul d).add m) (m.sub d) :=
    prove rationalRing rationalRingLaws (.cons d (.cons m (Variables.nil rationalRing)))
      (.add (.mul (.neg .one) e0) e1) (.sub e1 e0) rfl
  FiniteRatio.sub_nonneg_iff.mp (FiniteRatio.le_congr (equivalent_refl zero) (form _)
    (affine_nonneg n p one.neg m (fun y hy => FiniteRatio.le_congr (equivalent_refl zero)
      (equivalent_symm (form _)) (FiniteRatio.sub_nonneg_iff.mpr (g y hy)))))

/-- If the divided-power derivative of order `n` lies in the interval `J` at every rational point
between `x` and `x + h`, the error of the Taylor polynomial with terms below degree `n`, divided
by `h ^ n`, lies in `J`. -/
theorem quotient_mem (n : Nat) (p : List FiniteRatio) {x h : FiniteRatio} {J : RatioInterval}
    (g : ∀ y, Mem y ⟨x, x.add h⟩ → Mem (derivative n p y) J) : Mem (quotient n p x h) J :=
  And.intro (le_quotient n p (fun y hy => (g y hy).left))
    (quotient_le n p (fun y hy => (g y hy).right))

/-- At the step zero the Taylor quotient of order `n` is the derivative of order `n`. -/
theorem quotient_zero (n : Nat) (p : List FiniteRatio) (x : FiniteRatio) :
    Equivalent (quotient n p x zero) (derivative n p x) :=
  CoeffList.taylorQuotient_of_zero ratiosLaws ratiosLaws (ratios.isHom_id ratiosLaws) n p x
    (equivalent_refl zero)

/-- Points between two members of an interval are members. -/
theorem mem_of_between {I : RatioInterval} {a b y : FiniteRatio} (ha : Mem a I) (hb : Mem b I)
    (hy : Mem y ⟨a, b⟩) : Mem y I :=
  And.intro (FiniteRatio.le_trans (FiniteRatio.le_min ha.left hb.left) hy.left)
    (FiniteRatio.le_trans hy.right (FiniteRatio.max_le ha.right hb.right))

/-- The enclosure of the Taylor quotients is sharp: an interval `J` contains the Taylor quotients
of order `n` of all pairs `x`, `x + h` in `I` exactly when it contains the derivative of order
`n` at every point of `I`. -/
theorem quotient_mem_iff (n : Nat) (p : List FiniteRatio) (I J : RatioInterval) :
    Iff (∀ x h, Mem x I → Mem (x.add h) I → Mem (quotient n p x h) J)
      (∀ y, Mem y I → Mem (derivative n p y) J) :=
  Iff.intro
    (fun all y hy => RatioInterval.mem_congr (quotient_zero n p y) (all y zero hy
      (RatioInterval.mem_congr (equivalent_symm (rationalRingLaws.add_zero y)) hy)))
    (fun all _ _ hx hh => quotient_mem n p (fun y hy => all y (mem_of_between hx hh hy)))

end Omega.RatioPolynomial
