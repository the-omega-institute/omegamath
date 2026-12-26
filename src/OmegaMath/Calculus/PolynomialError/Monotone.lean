/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.PolynomialError.Bound
public import OmegaMath.Algebra.QuadraticExt.Polynomial
public import OmegaMath.Data.FiniteRatio.Dyadic

/-!
Omega original.

A polynomial with rational coefficients is monotone on a rational interval on whose rational
points its derivative is nonnegative. The proof halves the interval repeatedly and uses an
explicit quadratic bound of the error of the first-order expansion; no real number and no
intermediate point occurs.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3)
open FiniteRatio (Le Lt Equivalent zero one abs dyadic twoPow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open CoeffList (coeff eval hasse taylor taylorQuotient drop)

/-- A ratio that exceeds `y` by at most `K * 2 ^ -k` for every `k` is at most `y`. -/
theorem le_of_forall_dyadic {x y K : FiniteRatio}
    (h : ∀ k, Le x (y.add (K.mul (dyadic k)))) : Le x y :=
  (FiniteRatio.lt_or_le y x).elim
    (fun gap =>
      let s := K.num.natAbs
      let m := (x.sub y).denPred
      let k := m.succ.add s
      have small : Le (dyadic m) (x.sub y) :=
        FiniteRatio.dyadic_le_of_pos (FiniteRatio.sub_pos_iff.mpr gap)
      have bound : Le (x.sub y) (dyadic m.succ) :=
        FiniteRatio.le_trans (FiniteRatio.sub_le_iff_le_add.mpr (h k))
          (FiniteRatio.le_trans
            (FiniteRatio.mul_le_mul_of_nonneg_right
              (FiniteRatio.le_of_lt (FiniteRatio.dyadic_pos k))
              (FiniteRatio.le_trans (FiniteRatio.le_abs_self K) (FiniteRatio.abs_le_twoPow K)))
            (FiniteRatio.le_of_equivalent (FiniteRatio.twoPow_mul_dyadic s m.succ)))
      False.elim (Nat.lt_irrefl m
        (FiniteRatio.dyadic_le_iff.mp (FiniteRatio.le_trans small bound))))
    (fun done => done)

/-- The derivative of order `n` at `x + s`, read from the expansion of `p` at `x`. -/
theorem derivative_add (n : Nat) (p : List FiniteRatio) (x s : FiniteRatio) :
    Equivalent (eval ratios (hasse ratios n (taylor ratios (fun a => a) x p)) s)
      (derivative n p (x.add s)) :=
  CoeffList.eval_hasse_taylor ratiosLaws ratiosLaws (ratios.isHom_id ratiosLaws) n p x s

private theorem nsmul_nonneg (n : Nat) {a : FiniteRatio} (h : Le zero a) :
    Le zero (ratios.nsmul n a) :=
  Nat.rec (motive := fun n => Le zero (ratios.nsmul n a)) (FiniteRatio.le_refl zero)
    (fun _ ih => FiniteRatio.le_congr (rationalRingLaws.add_zero zero)
      (equivalent_refl _) (FiniteRatio.add_le_add ih h)) n

/-- A bound `C` for the second-order part of the first-order expansion of `p^[n]`. -/
private def curvature (n : Nat) (p : List FiniteRatio) (X W : FiniteRatio) : FiniteRatio :=
  value (drop Nat.zero.succ.succ (hasse ratios n (taylor ratios (fun a => a) X (absolute p)))) W

/-- Where the derivative of order `n + 1` is nonnegative at `x`, the derivative of order `n`
drops by at most `C * w²` over a step `w ≥ 0`. -/
private theorem drop_le (n : Nat) (p : List FiniteRatio) {x X w W : FiniteRatio}
    (hx : Le x.abs X) (h0 : Le zero w) (hw : Le w W) (hd : Le zero (derivative n.succ p x)) :
    Le (derivative n p x) ((derivative n p (x.add w)).add ((curvature n p X W).mul (w.mul w))) :=
  let L := hasse ratios n (taylor ratios (fun a => a) x p)
  let l0 := coeff ratios L Nat.zero
  let l1 := coeff ratios L Nat.zero.succ
  let rest := value (drop Nat.zero.succ.succ L) w
  let C := curvature n p X W
  have start : Equivalent l0 (derivative n p x) :=
    equivalent_trans (equivalent_symm (CoeffList.eval_of_zero ratiosLaws L (equivalent_refl zero)))
      (equivalent_trans (derivative_add n p x zero)
        (derivative_congr n p (rationalRingLaws.add_zero x)))
  have expand : Equivalent (derivative n p (x.add w)) (l0.add (w.mul (l1.add (w.mul rest)))) :=
    equivalent_symm (equivalent_trans
      (equivalent_symm (equivalent_trans (CoeffList.eval_eq_add_drop_one ratiosLaws L w)
        (FiniteRatio.add_congr (equivalent_refl l0) (FiniteRatio.mul_congr (equivalent_refl w)
          (CoeffList.eval_drop ratiosLaws Nat.zero.succ L w)))))
      (derivative_add n p x w))
  have slope : Le zero l1 :=
    let index := Nat.zero.succ.add n
    have at_x : Le zero (coeff ratios (taylor ratios (fun a => a) x p) index) :=
      FiniteRatio.le_congr (equivalent_refl zero)
        (equivalent_symm (CoeffList.coeff_taylor ratiosLaws ratiosLaws
          (ratios.isHom_id ratiosLaws) x p index))
        (Eq.subst (motive := fun k => Le zero (derivative k p x))
          ((congrArg Nat.succ (Nat.zero_add n)).symm.trans (Nat.succ_add Nat.zero n).symm) hd)
    FiniteRatio.le_congr (equivalent_refl zero)
      (equivalent_symm (CoeffList.coeff_hasse ratiosLaws n
        (taylor ratios (fun a => a) x p) Nat.zero.succ))
      (nsmul_nonneg (Nat.binomial index n) at_x)
  have bound : Le rest.abs C :=
    abs_value_le (((dominated_taylor p hx).hasse n).drop Nat.zero.succ.succ)
      (FiniteRatio.le_congr (equivalent_symm (FiniteRatio.abs_of_nonneg h0))
        (equivalent_refl W) hw)
  have sum : Le zero (C.add rest) :=
    FiniteRatio.le_congr (rationalRingLaws.add_neg rest)
      (rationalRingLaws.add_comm rest C)
      (FiniteRatio.add_le_add_left (FiniteRatio.le_trans (FiniteRatio.neg_le_abs rest) bound) rest)
  have gain : Le zero ((w.mul l1).add ((w.mul w).mul (C.add rest))) :=
    FiniteRatio.le_congr (rationalRingLaws.add_zero zero) (equivalent_refl _)
      (FiniteRatio.add_le_add (FiniteRatio.mul_nonneg h0 slope)
        (FiniteRatio.mul_nonneg (FiniteRatio.mul_nonneg h0 h0) sum))
  FiniteRatio.le_congr
    (equivalent_trans (rationalRingLaws.add_zero l0) start)
    (equivalent_trans
      (prove rationalRing rationalRingLaws
        (.cons l0 (.cons l1 (.cons rest (.cons w (.cons C (Variables.nil rationalRing))))))
        (.add e0 (.add (.mul e3 e1) (.mul (.mul e3 e3) (.add Omega.Polynomial.e4 e2))))
        (.add (.add e0 (.mul e3 (.add e1 (.mul e3 e2))))
          (.mul Omega.Polynomial.e4 (.mul e3 e3))) rfl)
      (FiniteRatio.add_congr (equivalent_symm expand) (equivalent_refl _)))
    (FiniteRatio.add_le_add_left gain l0)

private theorem half_nonneg {w : FiniteRatio} (h : Le zero w) : Le zero w.half :=
  FiniteRatio.mul_nonneg h (FiniteRatio.natDiv_nonneg Nat.zero.succ Nat.zero.succ.succ)

/-- Halving the step `k` times leaves a loss of at most `C * w² * 2 ^ -k`. -/
private theorem drop_le_dyadic (n : Nat) (p : List FiniteRatio) {a b X W : FiniteRatio}
    (hX : ∀ x, Le a x → Le x b → Le x.abs X)
    (hd : ∀ x, Le a x → Le x b → Le zero (derivative n.succ p x)) (k : Nat) :
    ∀ x w, Le a x → Le zero w → Le (x.add w) b → Le w W →
      Le (derivative n p x)
        ((derivative n p (x.add w)).add
          (((curvature n p X W).mul (w.mul w)).mul (dyadic k))) :=
  let C := curvature n p X W
  let D := derivative n p
  have before (x w : FiniteRatio) (h0 : Le zero w) : Le x (x.add w) :=
    FiniteRatio.le_congr (rationalRingLaws.add_zero x) (equivalent_refl _)
      (FiniteRatio.add_le_add_left h0 x)
  Nat.rec (motive := fun k => ∀ x w, Le a x → Le zero w → Le (x.add w) b → Le w W →
      Le (D x) ((D (x.add w)).add ((C.mul (w.mul w)).mul (dyadic k))))
    (fun x w ha h0 hb hw =>
      have hxb : Le x b := FiniteRatio.le_trans (before x w h0) hb
      FiniteRatio.le_congr (equivalent_refl (D x))
        (FiniteRatio.add_congr (equivalent_refl (D (x.add w)))
          (equivalent_symm (rationalRingLaws.mul_one (C.mul (w.mul w)))))
        (drop_le n p (hX x ha hxb) h0 hw (hd x ha hxb)))
    (fun k ih x w ha h0 hb hw =>
      let t := w.half
      let d := dyadic k.succ
      have ht : Le zero t := half_nonneg h0
      have whole : Equivalent (t.add t) w := FiniteRatio.half_add_half w
      have joined : Equivalent ((x.add t).add t) (x.add w) :=
        equivalent_trans (rationalRingLaws.add_assoc x t t)
          (FiniteRatio.add_congr (equivalent_refl x) whole)
      have last : Le ((x.add t).add t) b :=
        FiniteRatio.le_trans (FiniteRatio.le_of_equivalent joined) hb
      have small : Le t W := FiniteRatio.le_trans
        (FiniteRatio.le_congr (equivalent_refl t) whole (before t t ht)) hw
      have first := ih x t ha ht (FiniteRatio.le_trans (before (x.add t) t ht) last) small
      have second := ih (x.add t) t (FiniteRatio.le_trans ha (before x t ht)) ht last small
      let loss := (C.mul (t.mul t)).mul (dyadic k)
      have both : Le (D x) (((D ((x.add t).add t)).add loss).add loss) :=
        FiniteRatio.le_trans first (FiniteRatio.add_le_add_right second loss)
      have double : Equivalent loss ((C.mul (t.mul t)).mul (d.add d)) :=
        FiniteRatio.mul_congr (equivalent_refl _)
          (equivalent_symm (FiniteRatio.dyadic_add_self k))
      let v := D ((x.add t).add t)
      FiniteRatio.le_congr (equivalent_refl (D x))
        (equivalent_trans
          (FiniteRatio.add_congr
            (FiniteRatio.add_congr (equivalent_refl v) double) double)
          (equivalent_trans
            (prove rationalRing rationalRingLaws
              (.cons v (.cons C (.cons t (.cons d (Variables.nil rationalRing)))))
              (.add (.add e0 (.mul (.mul e1 (.mul e2 e2)) (.add e3 e3)))
                (.mul (.mul e1 (.mul e2 e2)) (.add e3 e3)))
              (.add e0 (.mul (.mul e1 (.mul (.add e2 e2) (.add e2 e2))) e3)) rfl)
            (FiniteRatio.add_congr (derivative_congr n p joined)
              (FiniteRatio.mul_congr (FiniteRatio.mul_congr (equivalent_refl C)
                (FiniteRatio.mul_congr whole whole)) (equivalent_refl d)))))
        both) k

/-- If the derivative of order `n + 1` is nonnegative at every rational point between `a ≤ b`,
the derivative of order `n` at `a` is at most that at `b`. -/
theorem derivative_le_derivative (n : Nat) (p : List FiniteRatio) {a b : FiniteRatio}
    (hab : Le a b) (hd : ∀ x, Le a x → Le x b → Le zero (derivative n.succ p x)) :
    Le (derivative n p a) (derivative n p b) :=
  let X := FiniteRatio.max a.abs b.abs
  let w := b.sub a
  have reach : Equivalent (a.add w) b :=
    equivalent_trans (rationalRingLaws.add_comm a w) (FiniteRatio.sub_add_cancel b a)
  le_of_forall_dyadic (fun k =>
    FiniteRatio.le_congr (equivalent_refl _)
      (FiniteRatio.add_congr (derivative_congr n p reach) (equivalent_refl _))
      (drop_le_dyadic n p (X := X) (W := w)
        (fun _ ha hb => FiniteRatio.abs_le_between ha hb
          (FiniteRatio.le_max_left a.abs b.abs) (FiniteRatio.le_max_right a.abs b.abs))
        hd k a w (FiniteRatio.le_refl a) (FiniteRatio.sub_nonneg_iff.mpr hab)
        (FiniteRatio.le_of_equivalent reach) (FiniteRatio.le_refl w)))

/-- A polynomial whose first derivative is nonnegative at every rational point between `a ≤ b`
has a value at `a` that is at most its value at `b`. -/
theorem value_le_value (p : List FiniteRatio) {a b : FiniteRatio} (hab : Le a b)
    (hd : ∀ x, Le a x → Le x b → Le zero (derivative Nat.zero.succ p x)) :
    Le (value p a) (value p b) :=
  FiniteRatio.le_congr (derivative_zero p a) (derivative_zero p b)
    (derivative_le_derivative Nat.zero p hab hd)

end Omega.RatioPolynomial
