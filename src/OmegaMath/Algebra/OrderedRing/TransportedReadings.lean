/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.OrderedRing.Certificate

/-!
Omega original.

Attainable differences between two nonnegative readings of a normalized five-point Gram form in
which two of the points are transported.
-/

noncomputable section

@[expose] public section

namespace Omega.OrderedRingOps

open Omega.Polynomial

variable {A : Type} {relation : A → A → Prop} {o : OrderedRingOps A relation}

/-- The normalized five-point Gram form with weights `x`, `y`, `z`, `w`, `v`. The entry `t` belongs
to the pairs `xy`, `zw`, `zv`, the reading `a` to `xz`, `yv`, the reading `b` to `yz`, `xw`, and the
readings `c`, `e`, `s` to `yw`, `xv`, `wv`. -/
def transportedForm (R : CommRingOps A relation) (t a b c e s x y z w v : A) : A :=
  R.add
    (R.add (R.add (R.add (R.add (R.square x) (R.square y)) (R.square z)) (R.square w)) (R.square v))
    (R.mul R.two
      (R.add (R.add (R.add (R.add (R.add
        (R.mul t (R.add (R.add (R.mul x y) (R.mul z w)) (R.mul z v)))
        (R.mul a (R.add (R.mul x z) (R.mul y v))))
        (R.mul b (R.add (R.mul y z) (R.mul x w))))
        (R.mul (R.mul c y) w)) (R.mul (R.mul e x) v)) (R.mul (R.mul s w) v)))

/-- The five-point form is nonnegative everywhere for some nonnegative readings with difference
`d` between the first two. -/
def TransportedReadings (o : OrderedRingOps A relation) (t d : A) : Prop :=
  Exists fun a : A => Exists fun b : A => Exists fun c : A => Exists fun e : A =>
  Exists fun s : A =>
    And (And (And (o.le o.ring.zero a) (o.le o.ring.zero b))
        (And (o.le o.ring.zero c) (And (o.le o.ring.zero e) (o.le o.ring.zero s))))
      (And (o.ring.eqv (o.ring.sub a b) d)
        (∀ x y z w v, o.le o.ring.zero (transportedForm o.ring t a b c e s x y z w v)))

/-- The three-case bound on the square `q` of a difference, with cleared denominators: the bound
`(1 - t²)²` when `2 t ≤ 1`, the bound `16 q ≤ (5 - 4 t)²` when `1 < 2 t` and
`(2 t - 1)² ≤ 4 (1 - t²)`, and the bound `(2 t - 1)² (1 - t²)` otherwise. -/
def TransportedCap (o : OrderedRingOps A relation) (t q : A) : Prop :=
  let R := o.ring
  let four := R.add R.two R.two
  let m := R.sub (R.mul R.two t) R.one
  let s := R.sub R.one (R.square t)
  And (o.le (R.mul R.two t) R.one → o.le q (R.square s))
    (And (Not (o.le (R.mul R.two t) R.one) → o.le (R.square m) (R.mul four s) →
        o.le (R.mul (R.square four) q) (R.square (R.sub (R.add R.one four) (R.mul four t))))
      (Not (o.le (R.mul R.two t) R.one) → Not (o.le (R.square m) (R.mul four s)) →
        o.le q (R.mul (R.square m) s)))

private def gapOf (t : Expr) : Expr := (Expr.two.mul t).sub .one
private def slackOf (t : Expr) : Expr := Expr.one.sub t.square

/-! ### Necessity -/

private theorem determinant_nonneg (law : o.Laws) {a b c : A}
    (form : ∀ u v : A, o.le o.ring.zero (o.ring.add (o.ring.mul a (o.ring.square u))
      (o.ring.add (o.ring.mul (o.ring.mul (o.ring.mul o.ring.two b) u) v)
        (o.ring.mul c (o.ring.square v))))) :
    And (o.le o.ring.zero a) (o.le o.ring.zero (o.ring.sub (o.ring.mul a c) (o.ring.square b))) :=
  let vars := Variables.cons a (.cons b (.cons c (.nil o.ring)))
  have test : ∀ u v : Expr, o.NonnegAt vars ((e0.mul u.square).add
      ((((Expr.two.mul e1).mul u).mul v).add (e2.mul v.square))) := fun u v =>
    form (Polynomial.eval o.ring vars u) (Polynomial.eval o.ring vars v)
  have lead : o.NonnegAt vars e0 := law.nonnegAt_of (test .one .zero) Omega.rfl
  have last : o.NonnegAt vars e2 := law.nonnegAt_of (test .zero .one) Omega.rfl
  have det : o.NonnegAt vars ((e0.mul e2).sub e1.square) :=
    (law.posAt_or_nonnegAt_neg e0).elim
      (fun p => law.nonnegAt_cancel p (law.nonnegAt_of (test e1.neg e0) Omega.rfl))
      (fun n =>
        have zero : o.ZeroAt vars e0 := law.zeroAt_of_nonneg lead n
        have scale : o.PosAt vars (e2.add .two) :=
          law.posAt_of (law.posAt_add law.posAt_two last) Omega.rfl
        have bound : o.NonnegAt vars e1.square.neg := law.nonnegAt_cancel scale
          (law.nonnegAt_of (law.nonnegAt_add (test (e2.add .one) e1.neg)
            (law.nonnegAt_of_zero (law.zeroAt_mul zero (e2.add .one).square.neg))) Omega.rfl)
        law.nonnegAt_of (law.nonnegAt_add bound (law.nonnegAt_of_zero (law.zeroAt_mul zero e2)))
          Omega.rfl)
  And.intro lead det

set_option maxRecDepth 2048 in
private theorem cap_of_readings (law : o.Laws) {t a b c e s : A}
    (ht1 : o.le t o.ring.one) (ha : o.le o.ring.zero a) (hb : o.le o.ring.zero b)
    (hc : o.le o.ring.zero c) (hd : o.le b a)
    (form : ∀ x y z w v, o.le o.ring.zero (transportedForm o.ring t a b c e s x y z w v)) :
    TransportedCap o t (o.ring.square (o.ring.sub a b)) :=
  let vars := Variables.cons t (.cons a (.cons b (.cons c (.nil o.ring))))
  let pair := fun u v => Variables.cons t (.cons a (.cons b (.cons c (.cons e (.cons s
    (.cons u (.cons v (.nil o.ring))))))))
  have two : o.PosAt vars .two := law.posAt_two
  have plus := determinant_nonneg law (a := o.ring.add o.ring.one a) (b := o.ring.add t b)
    (c := o.ring.add o.ring.one c) (fun u v =>
      show o.NonnegAt (pair u v) (((Expr.one.add e1).mul e6.square).add
          ((((Expr.two.mul (e0.add e2)).mul e6).mul e7).add ((Expr.one.add e3).mul e7.square))) from
        law.nonnegAt_cancel law.posAt_two (law.nonnegAt_of
          (show o.NonnegAt (pair u v)
              (transportedForm exprRing e0 e1 e2 e3 e4 e5 e6 e7 e6 e7 .zero) from
            form u v u v o.ring.zero) Omega.rfl))
  have minus := determinant_nonneg law (a := o.ring.sub o.ring.one a) (b := o.ring.sub t b)
    (c := o.ring.sub o.ring.one c) (fun u v =>
      show o.NonnegAt (pair u v) (((Expr.one.sub e1).mul e6.square).add
          ((((Expr.two.mul (e0.sub e2)).mul e6).mul e7).add ((Expr.one.sub e3).mul e7.square))) from
        law.nonnegAt_cancel law.posAt_two (law.nonnegAt_of
          (show o.NonnegAt (pair u v)
              (transportedForm exprRing e0 e1 e2 e3 e4 e5 e6 e7 e6.neg e7.neg .zero) from
            form u v (o.ring.neg u) (o.ring.neg v) o.ring.zero) Omega.rfl))
  let d := e1.sub e2
  let m := gapOf e0
  let k := slackOf e0
  have nonnegA : o.NonnegAt vars e1 := ha
  have nonnegB : o.NonnegAt vars e2 := hb
  have nonnegC : o.NonnegAt vars e3 := hc
  have gap : o.NonnegAt vars d := law.sub_nonneg_iff.mpr hd
  have below : o.NonnegAt vars (Expr.one.sub e0) := law.sub_nonneg_iff.mpr ht1
  have belowA : o.NonnegAt vars (Expr.one.sub e1) := minus.left
  have detPlus : o.NonnegAt vars
      (((Expr.one.add e1).mul (Expr.one.add e3)).sub (e0.add e2).square) := plus.right
  have detMinus : o.NonnegAt vars
      (((Expr.one.sub e1).mul (Expr.one.sub e3)).sub (e0.sub e2).square) := minus.right
  have single : o.NonnegAt vars ((Expr.one.sub e1).sub (e0.sub e2).square) :=
    law.nonnegAt_of (law.nonnegAt_add detMinus (law.nonnegAt_mul belowA nonnegC)) Omega.rfl
  have double : o.NonnegAt vars
      (k.sub (d.square.add ((Expr.two.mul (Expr.one.sub e0)).mul (e1.mul e2)))) :=
    law.nonnegAt_cancel two (law.nonnegAt_of (law.nonnegAt_add
      (law.nonnegAt_mul belowA detPlus)
      (law.nonnegAt_mul (law.nonnegAt_add (law.nonnegAt_of_pos law.posAt_one) nonnegA) detMinus))
      Omega.rfl)
  let five := (Expr.one.add Expr.four).sub (Expr.four.mul e0)
  have middle : o.NonnegAt vars (five.sub (Expr.four.mul d)) :=
    law.nonnegAt_of (law.nonnegAt_add
      (law.nonnegAt_mul (law.nonnegAt_of_pos law.posAt_four) single)
      (law.nonnegAt_square ((Expr.two.mul e2).sub m))) Omega.rfl
  And.intro
    (fun low =>
      have left : o.NonnegAt vars (Expr.one.sub (Expr.two.mul e0)) := law.sub_nonneg_iff.mpr low
      have bound : o.NonnegAt vars (k.sub d) := law.nonnegAt_of (law.nonnegAt_add single
        (law.nonnegAt_add (law.nonnegAt_mul left nonnegB) (law.nonnegAt_square e2))) Omega.rfl
      law.square_le_square (law.sub_nonneg_iff.mpr hd) (law.sub_nonneg_iff.mp bound))
    (And.intro
      (fun _ _ => law.le_of_nonnegAt (vars := vars) (a := Expr.four.square.mul d.square)
        (b := five.square) (law.nonnegAt_of (law.nonnegAt_mul middle (law.nonnegAt_add middle
          (law.nonnegAt_mul (law.nonnegAt_mul (law.nonnegAt_of_pos law.posAt_two)
            (law.nonnegAt_of_pos law.posAt_four)) gap))) Omega.rfl))
      (fun right far =>
        have posM : o.PosAt vars m := law.posAt_sub (vars := vars) (a := Expr.one)
          (b := Expr.two.mul e0) right
        have nonnegM := law.nonnegAt_of_pos posM
        have wide : o.NonnegAt vars (m.square.sub (Expr.four.mul k)) := law.nonnegAt_of_pos
          (law.posAt_sub (vars := vars) (a := Expr.four.mul k) (b := m.square) far)
        have room : o.NonnegAt vars (m.square.sub (d.add d)) := law.nonnegAt_cancel two
          (law.nonnegAt_of (law.nonnegAt_add middle wide) Omega.rfl)
        law.le_of_nonnegAt (vars := vars) (a := d.square) (b := m.square.mul k)
          ((law.nonnegAt_or_neg (d.sub (m.mul e2))).elim
            (fun small => law.nonnegAt_of (law.nonnegAt_add
              (law.nonnegAt_mul (law.nonnegAt_square m) single)
              (law.nonnegAt_mul small (law.nonnegAt_add room small))) Omega.rfl)
            (fun large => law.nonnegAt_of (law.nonnegAt_add
              (law.nonnegAt_mul (law.nonnegAt_square m) double)
              (law.nonnegAt_mul (law.nonnegAt_mul (law.nonnegAt_of_pos law.posAt_two) below)
                (law.nonnegAt_mul large (law.nonnegAt_add
                  (law.nonnegAt_add (law.nonnegAt_mul nonnegM nonnegB) gap)
                  (law.nonnegAt_mul nonnegM gap))))) Omega.rfl))))

/-! ### Sufficiency -/

/-- Four-point readings with difference `d` that leave room for the fifth point. -/
private def FourWitness (o : OrderedRingOps A relation) (t d a b : A) : Prop :=
  let R := o.ring
  And (And (o.le R.zero b) (And (o.le b t) (o.le a R.one)))
    (And (And (o.lt b R.one) (R.eqv (R.sub a b) d))
      (And (o.le R.zero (R.sub (R.add R.one a) (R.square (R.add t b))))
        (o.le R.zero (R.sub (R.sub R.one a) (R.square (R.sub t b))))))

private theorem low_witness (law : o.Laws) {t d : A} (ht : o.le o.ring.zero t)
    (hd : o.le o.ring.zero d) (h : o.le d (o.ring.sub o.ring.one (o.ring.square t))) :
    FourWitness o t d d o.ring.zero :=
  let R := law.ring
  let vars := Variables.cons t (.cons d (.nil o.ring))
  have room : o.NonnegAt vars ((slackOf e0).sub e1) := law.sub_nonneg_iff.mpr h
  have gap : o.NonnegAt vars e1 := hd
  And.intro (And.intro (law.le_refl _) (And.intro ht
      (law.le_of_nonnegAt (vars := vars) (a := e1) (b := Expr.one)
        (law.nonnegAt_of (law.nonnegAt_add room (law.nonnegAt_square e0)) Omega.rfl))))
    (And.intro (And.intro law.zero_lt_one (R.trans (R.add_congr (R.refl d) R.neg_zero)
        (R.add_zero d)))
      (And.intro
        (show o.NonnegAt vars ((Expr.one.add e1).sub (e0.add .zero).square) from
          law.nonnegAt_of (law.nonnegAt_add room (law.nonnegAt_add gap gap)) Omega.rfl)
        (show o.NonnegAt vars ((Expr.one.sub e1).sub (e0.sub .zero).square) from
          law.nonnegAt_of room Omega.rfl)))

private theorem middle_witness (law : o.Laws) {t d j : A} (ht : o.le o.ring.zero t)
    (ht1 : o.le t o.ring.one) (hd : o.le o.ring.zero d)
    (hj : let vars := Variables.cons t (.cons d (.cons j (.nil o.ring)))
      o.ZeroAt vars ((((Expr.one.add Expr.four).sub (Expr.four.mul e0)).mul e2).sub .one))
    (hm : let vars := Variables.cons t (.cons d (.cons j (.nil o.ring)))
      And (o.PosAt vars (gapOf e0))
        (o.NonnegAt vars ((Expr.four.mul (slackOf e0)).sub (gapOf e0).square)))
    (h : let vars := Variables.cons t (.cons d (.cons j (.nil o.ring)))
      o.NonnegAt vars ((((Expr.one.add Expr.four).sub (Expr.four.mul e0)).square).sub
        (Expr.four.square.mul e1.square))) :
    Exists fun a : A => Exists fun b : A => FourWitness o t d a b :=
  let vars := Variables.cons t (.cons d (.cons j (.nil o.ring)))
  let k := (Expr.one.add Expr.four).sub (Expr.four.mul e0)
  let m := gapOf e0
  let s := e1.mul e2
  let a := (Expr.two.add .one).mul s
  let b := (Expr.two.mul m).mul s
  have one : o.NonnegAt vars .one := law.nonnegAt_of_pos law.posAt_one
  have two : o.NonnegAt vars .two := law.nonnegAt_of_pos law.posAt_two
  have quad : o.NonnegAt vars Expr.four := law.nonnegAt_of_pos law.posAt_four
  have nonnegT : o.NonnegAt vars e0 := ht
  have below : o.NonnegAt vars (Expr.one.sub e0) := law.sub_nonneg_iff.mpr ht1
  have gap : o.NonnegAt vars e1 := hd
  have posK : o.PosAt vars k := law.posAt_of (law.posAt_add law.posAt_one
    (law.nonnegAt_mul quad below)) Omega.rfl
  have inverse : o.ZeroAt vars ((k.mul e2).sub .one) := hj
  have scaled : o.ZeroAt vars ((k.mul s).sub e1) :=
    law.zeroAt_of (law.zeroAt_mul inverse e1) Omega.rfl
  have bound : o.NonnegAt vars (k.sub (Expr.four.mul e1)) := law.nonnegAt_sub
    (law.le_of_square_le_square (law.nonnegAt_of_pos posK) (law.le_of_nonnegAt (vars := vars)
      (a := (Expr.four.mul e1).square) (b := k.square)
      (law.nonnegAt_of (show o.NonnegAt vars (k.square.sub (Expr.four.square.mul e1.square)) from h)
        Omega.rfl)))
  have nonnegS : o.NonnegAt vars s := law.nonnegAt_cancel posK
    (law.nonnegAt_of (law.nonnegAt_add gap (law.nonnegAt_of_zero scaled)) Omega.rfl)
  have unit : o.NonnegAt vars (Expr.one.sub (Expr.four.mul s)) := law.nonnegAt_cancel posK
    (law.nonnegAt_of (law.nonnegAt_add bound
      (law.nonnegAt_of_zero (law.zeroAt_mul scaled Expr.four.neg))) Omega.rfl)
  have nonnegM : o.NonnegAt vars m := law.nonnegAt_of_pos hm.left
  have room : o.NonnegAt vars ((Expr.four.mul (slackOf e0)).sub m.square) := hm.right
  have slack : o.NonnegAt vars (slackOf e0) :=
    law.nonnegAt_of (law.nonnegAt_mul below (law.nonnegAt_add one nonnegT)) Omega.rfl
  have core : o.NonnegAt vars (((Expr.one.sub (Expr.four.mul s)).mul (slackOf e0)).add
      ((s.mul (Expr.one.sub (Expr.four.mul s))).mul m.square)) :=
    law.nonnegAt_add (law.nonnegAt_mul unit slack)
      (law.nonnegAt_mul (law.nonnegAt_mul nonnegS unit) (law.nonnegAt_square m))
  Exists.intro (Polynomial.eval o.ring vars a) (Exists.intro (Polynomial.eval o.ring vars b)
    (And.intro
      (And.intro (law.nonnegAt_mul (law.nonnegAt_mul two nonnegM) nonnegS)
        (And.intro
          (law.le_of_nonnegAt (vars := vars) (a := b) (b := e0)
            (law.nonnegAt_cancel law.posAt_two (law.nonnegAt_of
              (law.nonnegAt_add one (law.nonnegAt_mul nonnegM unit)) Omega.rfl)))
          (law.le_of_nonnegAt (vars := vars) (a := a) (b := Expr.one)
            (law.nonnegAt_of (law.nonnegAt_add unit nonnegS) Omega.rfl))))
      (And.intro
        (And.intro
          (fun k => law.posAt_absurd (vars := vars)
            (a := Expr.one.sub b)
            (law.posAt_cancel two (law.posAt_of (law.posAt_add law.posAt_one
              (law.nonnegAt_add unit (law.nonnegAt_mul (law.nonnegAt_mul quad nonnegS)
                (law.nonnegAt_mul two below)))) Omega.rfl))
            (law.nonnegAt_of (law.nonnegAt_sub (vars := vars) (a := Expr.one) (b := b) k)
              Omega.rfl))
          (law.eqv_of_zeroAt (vars := vars) (a := a.sub b) (b := e1)
            (law.zeroAt_of scaled Omega.rfl)))
        (And.intro
          (show o.NonnegAt vars ((Expr.one.add a).sub (e0.add b).square) from
            law.nonnegAt_of (law.nonnegAt_add core
              (law.nonnegAt_mul (law.nonnegAt_mul two nonnegS) room)) Omega.rfl)
          (show o.NonnegAt vars ((Expr.one.sub a).sub (e0.sub b).square) from
            law.nonnegAt_of core Omega.rfl)))))

private theorem high_witness (law : o.Laws) {t d j : A} (ht1 : o.le t o.ring.one)
    (hd : o.le o.ring.zero d)
    (hj : let vars := Variables.cons t (.cons d (.cons j (.nil o.ring)))
      o.ZeroAt vars (((gapOf e0).mul e2).sub .one))
    (hm : let vars := Variables.cons t (.cons d (.cons j (.nil o.ring)))
      And (o.PosAt vars (gapOf e0))
        (o.PosAt vars ((gapOf e0).square.sub (Expr.four.mul (slackOf e0)))))
    (h : let vars := Variables.cons t (.cons d (.cons j (.nil o.ring)))
      o.NonnegAt vars (((gapOf e0).square.mul (slackOf e0)).sub e1.square)) :
    Exists fun a : A => Exists fun b : A => FourWitness o t d a b :=
  let vars := Variables.cons t (.cons d (.cons j (.nil o.ring)))
  let m := gapOf e0
  let b := e1.mul e2
  let a := (Expr.two.mul e0).mul b
  have one : o.NonnegAt vars .one := law.nonnegAt_of_pos law.posAt_one
  have two : o.NonnegAt vars .two := law.nonnegAt_of_pos law.posAt_two
  have quad : o.NonnegAt vars Expr.four := law.nonnegAt_of_pos law.posAt_four
  have below : o.NonnegAt vars (Expr.one.sub e0) := law.sub_nonneg_iff.mpr ht1
  have gap : o.NonnegAt vars e1 := hd
  have posM : o.PosAt vars m := hm.left
  have inverse : o.ZeroAt vars ((m.mul e2).sub .one) := hj
  have scaled : o.ZeroAt vars ((m.mul b).sub e1) :=
    law.zeroAt_of (law.zeroAt_mul inverse e1) Omega.rfl
  have bound : o.NonnegAt vars ((m.square.mul (slackOf e0)).sub e1.square) := h
  have nonnegB : o.NonnegAt vars b := law.nonnegAt_cancel posM
    (law.nonnegAt_of (law.nonnegAt_add gap (law.nonnegAt_of_zero scaled)) Omega.rfl)
  have core : o.NonnegAt vars ((slackOf e0).sub b.square) :=
    law.nonnegAt_cancel (law.posAt_mul posM posM) (law.nonnegAt_of (law.nonnegAt_add bound
      (law.nonnegAt_of_zero (law.zeroAt_mul scaled ((m.mul b).add e1).neg))) Omega.rfl)
  have small : o.NonnegAt vars (m.sub (Expr.two.mul b)) :=
    (law.nonnegAt_or_neg (m.sub (Expr.two.mul b))).elim (fun k => k)
      (fun k => False.elim (law.posAt_absurd
        (show o.PosAt vars (m.square.sub (Expr.four.mul (slackOf e0))) from hm.right)
        (law.nonnegAt_of (law.nonnegAt_add (law.nonnegAt_mul quad core)
          (law.nonnegAt_mul k (law.nonnegAt_add k
            (law.nonnegAt_mul two (law.nonnegAt_of_pos posM))))) Omega.rfl)))
  Exists.intro (Polynomial.eval o.ring vars a) (Exists.intro (Polynomial.eval o.ring vars b)
    (And.intro
      (And.intro nonnegB
        (And.intro
          (law.le_of_nonnegAt (vars := vars) (a := b) (b := e0)
            (law.nonnegAt_cancel law.posAt_two (law.nonnegAt_of
              (law.nonnegAt_add one small) Omega.rfl)))
          (law.le_of_nonnegAt (vars := vars) (a := a) (b := Expr.one)
            (law.nonnegAt_of (law.nonnegAt_add core (law.nonnegAt_square (e0.sub b)))
              Omega.rfl))))
      (And.intro
        (And.intro
          (fun k => law.posAt_absurd (vars := vars) (a := Expr.one.sub b)
            (law.posAt_cancel two (law.posAt_of (law.posAt_add law.posAt_one
              (law.nonnegAt_add small (law.nonnegAt_mul two below))) Omega.rfl))
            (law.nonnegAt_of (law.nonnegAt_sub (vars := vars) (a := Expr.one) (b := b) k)
              Omega.rfl))
          (law.eqv_of_zeroAt (vars := vars) (a := a.sub b) (b := e1)
            (law.zeroAt_of scaled Omega.rfl)))
        (And.intro
          (show o.NonnegAt vars ((Expr.one.add a).sub (e0.add b).square) from
            law.nonnegAt_of core Omega.rfl)
          (show o.NonnegAt vars ((Expr.one.sub a).sub (e0.sub b).square) from
            law.nonnegAt_of core Omega.rfl)))))

private def e8 : Expr :=
  .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

private def e9 : Expr :=
  .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

private theorem extended_form (law : o.Laws) {t a b f g : A}
    (hf : o.ring.eqv (o.ring.add f (o.ring.mul b g)) a)
    (hg : o.ring.eqv (o.ring.add (o.ring.mul b f) g) t)
    (plus : o.le o.ring.zero
      (o.ring.sub (o.ring.add o.ring.one a) (o.ring.square (o.ring.add t b))))
    (minus : o.le o.ring.zero
      (o.ring.sub (o.ring.sub o.ring.one a) (o.ring.square (o.ring.sub t b))))
    (x y z w v : A) :
    o.le o.ring.zero (transportedForm o.ring t a b o.ring.zero
      (o.ring.add (o.ring.mul t f) (o.ring.mul a g)) (o.ring.mul t g) x y z w v) :=
  let vars := Variables.cons t (.cons a (.cons b (.cons x (.cons y (.cons z (.cons w (.cons v
    (.cons f (.cons g (.nil o.ring))))))))))
  let form := fun x y z w => transportedForm exprRing e0 e1 e2 .zero .zero .zero x y z w .zero
  have zf : o.ZeroAt vars ((e8.add (e2.mul e9)).sub e1) := law.zeroAt_sub hf
  have zg : o.ZeroAt vars (((e2.mul e8).add e9).sub e0) := law.zeroAt_sub hg
  have base : ∀ x y z w : A,
      let short := Variables.cons t (.cons a (.cons b (.cons x (.cons y (.cons z (.cons w
        (.nil o.ring)))))))
      o.NonnegAt short (form e3 e4 e5 e6) := fun x y z w =>
    let short := Variables.cons t (.cons a (.cons b (.cons x (.cons y (.cons z (.cons w
      (.nil o.ring)))))))
    have hp : o.NonnegAt short ((Expr.one.add e1).sub (e0.add e2).square) := plus
    have hm : o.NonnegAt short ((Expr.one.sub e1).sub (e0.sub e2).square) := minus
    law.nonnegAt_cancel law.posAt_two (law.nonnegAt_of (law.nonnegAt_add
      (law.nonnegAt_add
        (law.nonnegAt_square ((e4.add e6).add ((e0.add e2).mul (e3.add e5))))
        (law.nonnegAt_mul hp (law.nonnegAt_square (e3.add e5))))
      (law.nonnegAt_add
        (law.nonnegAt_square ((e4.sub e6).add ((e0.sub e2).mul (e3.sub e5))))
        (law.nonnegAt_mul hm (law.nonnegAt_square (e3.sub e5))))) Omega.rfl)
  have test : ∀ x y z w : Expr, o.NonnegAt vars (form x y z w) := fun x y z w =>
    base (Polynomial.eval o.ring vars x) (Polynomial.eval o.ring vars y)
      (Polynomial.eval o.ring vars z) (Polynomial.eval o.ring vars w)
  have slack : o.NonnegAt vars ((Expr.one.sub (e8.mul e1)).sub (e9.mul e0)) :=
    law.nonnegAt_of (law.nonnegAt_add (test .one e9.neg e8.neg .zero)
      (law.nonnegAt_of_zero (law.zeroAt_add (law.zeroAt_mul zf e8.neg)
        (law.zeroAt_mul zg e9.neg)))) Omega.rfl
  show o.NonnegAt vars (transportedForm exprRing e0 e1 e2 .zero
      ((e0.mul e8).add (e1.mul e9)) (e0.mul e9) e3 e4 e5 e6 e7) from
    law.nonnegAt_of (law.nonnegAt_add
      (law.nonnegAt_add (test e3 (e4.add (e8.mul e7)) (e5.add (e9.mul e7)) e6)
        (law.nonnegAt_mul slack (law.nonnegAt_square e7)))
      (law.nonnegAt_of_zero (law.zeroAt_add
        (law.zeroAt_mul zf ((e8.mul e7.square).add (Expr.two.mul (e4.mul e7))).neg)
        (law.zeroAt_mul zg ((e9.mul e7.square).add (Expr.two.mul (e5.mul e7))).neg)))) Omega.rfl

/-- Every positive element has an inverse. -/
def PositiveInverses (o : OrderedRingOps A relation) : Prop :=
  ∀ a, o.lt o.ring.zero a → Exists fun i => o.ring.eqv (o.ring.mul a i) o.ring.one

private theorem readings_of_witness (law : o.Laws) (inv : PositiveInverses o) {t d a b : A}
    (ht : o.le o.ring.zero t) (ht1 : o.le t o.ring.one) (hd : o.le o.ring.zero d)
    (h : FourWitness o t d a b) : TransportedReadings o t d :=
  let R := law.ring
  let short := Variables.cons b (.nil o.ring)
  have nonnegB : o.NonnegAt short e0 := h.left.left
  have gapB : o.PosAt short (Expr.one.sub e0) :=
    law.posAt_sub (vars := short) (a := e0) (b := Expr.one) h.right.left.left
  have posDen : o.PosAt short (Expr.one.sub e0.square) := law.posAt_of
    (law.posAt_mul gapB (law.posAt_add gapB (law.nonnegAt_add nonnegB nonnegB))) Omega.rfl
  (inv _ posDen).elim fun i hi =>
    let vars := Variables.cons t (.cons a (.cons b (.cons i (.nil o.ring))))
    let f := (e1.sub (e2.mul e0)).mul e3
    let g := (e0.sub (e2.mul e1)).mul e3
    have inverse : o.ZeroAt vars (((Expr.one.sub e2.square).mul e3).sub .one) := law.zeroAt_sub hi
    have nonnegT : o.NonnegAt vars e0 := ht
    have low : o.NonnegAt vars e2 := h.left.left
    have order : o.le b a := law.sub_nonneg_iff.mp
      (law.le_congr (R.refl _) (R.symm h.right.left.right) hd)
    have nonnegA : o.NonnegAt vars e1 := law.le_trans h.left.left order
    have ab : o.NonnegAt vars (e1.sub e2) := law.sub_nonneg_iff.mpr order
    have bt : o.NonnegAt vars (e0.sub e2) := law.sub_nonneg_iff.mpr h.left.right.left
    have a1 : o.NonnegAt vars (Expr.one.sub e1) := law.sub_nonneg_iff.mpr h.left.right.right
    have t1 : o.NonnegAt vars (Expr.one.sub e0) := law.sub_nonneg_iff.mpr ht1
    have den : o.PosAt vars (Expr.one.sub e2.square) := posDen
    have nonnegI : o.NonnegAt vars e3 := law.nonnegAt_cancel den (law.nonnegAt_of
      (law.nonnegAt_add (law.nonnegAt_of_pos law.posAt_one) (law.nonnegAt_of_zero inverse))
      Omega.rfl)
    have nonnegF : o.NonnegAt vars f := law.nonnegAt_mul (law.nonnegAt_of
      (law.nonnegAt_add ab (law.nonnegAt_mul low t1)) Omega.rfl) nonnegI
    have nonnegG : o.NonnegAt vars g := law.nonnegAt_mul (law.nonnegAt_of
      (law.nonnegAt_add bt (law.nonnegAt_mul low a1)) Omega.rfl) nonnegI
    let F := Polynomial.eval o.ring vars f
    let G := Polynomial.eval o.ring vars g
    have hf : o.ring.eqv (o.ring.add F (o.ring.mul b G)) a :=
      law.eqv_of_zeroAt (vars := vars) (a := f.add (e2.mul g)) (b := e1)
        (law.zeroAt_of (law.zeroAt_mul inverse e1) Omega.rfl)
    have hg : o.ring.eqv (o.ring.add (o.ring.mul b F) G) t :=
      law.eqv_of_zeroAt (vars := vars) (a := (e2.mul f).add g) (b := e0)
        (law.zeroAt_of (law.zeroAt_mul inverse e0) Omega.rfl)
    Exists.intro a (Exists.intro b (Exists.intro o.ring.zero (Exists.intro
      (o.ring.add (o.ring.mul t F) (o.ring.mul a G)) (Exists.intro (o.ring.mul t G)
        (And.intro
          (And.intro (And.intro nonnegA h.left.left)
            (And.intro (law.le_refl _) (And.intro
              (law.nonnegAt_add (law.nonnegAt_mul nonnegT nonnegF)
                (law.nonnegAt_mul nonnegA nonnegG))
              (law.nonnegAt_mul nonnegT nonnegG))))
          (And.intro h.right.left.right
            (extended_form law hf hg h.right.right.left h.right.right.right)))))))

private theorem readings_of_cap (law : o.Laws) (inv : PositiveInverses o) {t d : A}
    (ht : o.le o.ring.zero t) (ht1 : o.le t o.ring.one) (hd : o.le o.ring.zero d)
    (cap : TransportedCap o t (o.ring.square d)) : TransportedReadings o t d :=
  let short := Variables.cons t (.nil o.ring)
  have below : o.NonnegAt short (Expr.one.sub e0) := law.sub_nonneg_iff.mpr ht1
  have nonnegT : o.NonnegAt short e0 := ht
  have slack : o.NonnegAt short (slackOf e0) := law.nonnegAt_of (law.nonnegAt_mul below
    (law.nonnegAt_add (law.nonnegAt_of_pos law.posAt_one) nonnegT)) Omega.rfl
  (law.le_or_not_le (o.ring.mul o.ring.two t) o.ring.one).elim
    (fun low => readings_of_witness law inv ht ht1 hd
      (low_witness law ht hd (law.le_of_square_le_square slack (cap.left low))))
    (fun right =>
      have posM : o.PosAt short (gapOf e0) :=
        law.posAt_sub (vars := short) (a := Expr.one) (b := Expr.two.mul e0) right
      (law.le_or_not_le (Polynomial.eval o.ring short (gapOf e0).square)
          (Polynomial.eval o.ring short (Expr.four.mul (slackOf e0)))).elim
        (fun near =>
          have posK : o.PosAt short ((Expr.one.add Expr.four).sub (Expr.four.mul e0)) :=
            law.posAt_of (law.posAt_add law.posAt_one
              (law.nonnegAt_mul (law.nonnegAt_of_pos law.posAt_four) below)) Omega.rfl
          (inv _ posK).elim fun _ hj =>
            (middle_witness law ht ht1 hd (law.zeroAt_sub hj)
              (And.intro posM (law.nonnegAt_sub near))
              (law.nonnegAt_sub (cap.right.left right near))).elim
              fun _ e => e.elim fun _ w => readings_of_witness law inv ht ht1 hd w)
        (fun far =>
          (inv _ posM).elim fun _ hj =>
            (high_witness law ht1 hd (law.zeroAt_sub hj)
              (And.intro posM (law.posAt_sub far))
              (law.nonnegAt_sub (cap.right.right right far))).elim
              fun _ e => e.elim fun _ w => readings_of_witness law inv ht ht1 hd w))

/-! ### The criterion -/

private theorem readings_swap (law : o.Laws) {t d f : A} (hf : o.ring.eqv (o.ring.neg d) f)
    (h : TransportedReadings o t d) : TransportedReadings o t f :=
  let R := law.ring
  let ⟨a, b, c, e, s, nonneg, gap, form⟩ := h
  have turn : o.ring.eqv (o.ring.sub b a) f :=
    R.trans (law.eval_eqv (vars := Variables.cons a (.cons b (.nil o.ring)))
      (e1.sub e0) (e0.sub e1).neg Omega.rfl) (R.trans (R.neg_congr gap) hf)
  Exists.intro b (Exists.intro a (Exists.intro e (Exists.intro c (Exists.intro s
    (And.intro
      (And.intro (And.intro nonneg.left.right nonneg.left.left)
        (And.intro nonneg.right.right.left
          (And.intro nonneg.right.left nonneg.right.right.right)))
      (And.intro turn (fun x y z w v =>
        let vars := Variables.cons t (.cons a (.cons b (.cons c (.cons e (.cons s (.cons x
          (.cons y (.cons z (.cons w (.cons v (.nil o.ring)))))))))))
        let e10 : Expr := .var
          (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
        show o.NonnegAt vars
            (transportedForm exprRing e0 e2 e1 e4 e3 e5 e6 e7 e8 e9 e10) from
          law.nonnegAt_of (show o.NonnegAt vars
            (transportedForm exprRing e0 e1 e2 e3 e4 e5 e7 e6 e8 e10 e9) from
              form y x z v w) Omega.rfl)))))))

private theorem cap_congr (law : o.Laws) {t p q : A} (h : o.ring.eqv p q)
    (cap : TransportedCap o t p) : TransportedCap o t q :=
  let R := law.ring
  And.intro (fun k => law.le_congr h (R.refl _) (cap.left k))
    (And.intro
      (fun k g => law.le_congr (R.mul_congr (R.refl _) h) (R.refl _) (cap.right.left k g))
      (fun k g => law.le_congr h (R.refl _) (cap.right.right k g)))

private theorem readings_iff_cap (law : o.Laws) (inv : PositiveInverses o) (t d : A)
    (ht : o.le o.ring.zero t) (ht1 : o.le t o.ring.one) :
    Iff (TransportedReadings o t d) (TransportedCap o t (o.ring.square d)) :=
  let R := law.ring
  have necessary : ∀ {d : A}, o.le o.ring.zero d → TransportedReadings o t d →
      TransportedCap o t (o.ring.square d) := fun hd h =>
    let ⟨_, _, _, _, _, nonneg, gap, form⟩ := h
    cap_congr law (R.mul_congr gap gap) (cap_of_readings law ht1 nonneg.left.left nonneg.left.right
      nonneg.right.left (law.sub_nonneg_iff.mp (law.le_congr (R.refl _) (R.symm gap) hd)) form)
  have even : o.ring.eqv (o.ring.square (o.ring.neg d)) (o.ring.square d) :=
    law.eval_eqv (vars := Variables.cons d (.nil o.ring)) e0.neg.square e0.square Omega.rfl
  (law.le_total o.ring.zero d).elim
    (fun hd => Iff.intro (necessary hd) (readings_of_cap law inv ht ht1 hd))
    (fun hd =>
      have hn := law.neg_nonneg hd
      Iff.intro
        (fun h => cap_congr law even (necessary hn (readings_swap law (R.refl _) h)))
        (fun cap => readings_swap law (R.neg_neg d)
          (readings_of_cap law inv ht ht1 hn (cap_congr law (R.symm even) cap))))

private theorem le_one_of_readings (law : o.Laws) {t d : A} (h : TransportedReadings o t d) :
    o.le t o.ring.one :=
  let ⟨a, b, c, e, s, _, _, form⟩ := h
  let vars := Variables.cons t (.cons a (.cons b (.cons c (.cons e (.cons s (.nil o.ring))))))
  law.le_of_nonnegAt (vars := vars) (a := e0) (b := .one)
    (law.nonnegAt_cancel law.posAt_two (law.nonnegAt_of
      (show o.NonnegAt vars
          (transportedForm exprRing e0 e1 e2 e3 e4 e5 .one Expr.one.neg .zero .zero .zero) from
        form o.ring.one (o.ring.neg o.ring.one) o.ring.zero o.ring.zero o.ring.zero) Omega.rfl))

private theorem le_one_of_cap (law : o.Laws) {t d : A}
    (cap : TransportedCap o t (o.ring.square d)) : o.le t o.ring.one :=
  let vars := Variables.cons t (.cons d (.nil o.ring))
  let m := gapOf e0
  let k := slackOf e0
  (law.le_or_not_le t o.ring.one).elim (fun h => h) (fun h =>
    have over : o.PosAt vars (e0.sub .one) :=
      law.posAt_sub (vars := vars) (a := .one) (b := e0) h
    have posM : o.PosAt vars m := law.posAt_of
      (law.posAt_add law.posAt_one (law.nonnegAt_of_pos (law.posAt_mul law.posAt_two over)))
      Omega.rfl
    have negK : o.PosAt vars k.neg := law.posAt_of (law.posAt_mul over
      (law.posAt_add over (law.nonnegAt_of_pos law.posAt_two))) Omega.rfl
    have right : Not (o.le (o.ring.mul o.ring.two t) o.ring.one) := fun low =>
      law.posAt_absurd posM (law.nonnegAt_of
        (law.nonnegAt_sub (vars := vars) (a := Expr.two.mul e0) (b := .one) low) Omega.rfl)
    have far : Not (o.le (Polynomial.eval o.ring vars m.square)
        (Polynomial.eval o.ring vars (Expr.four.mul k))) := fun near =>
      law.posAt_absurd (law.posAt_mul law.posAt_four negK) (law.nonnegAt_of (law.nonnegAt_add
        (law.nonnegAt_sub (vars := vars) (a := m.square) (b := Expr.four.mul k) near)
        (law.nonnegAt_square m)) Omega.rfl)
    False.elim (law.posAt_absurd (law.posAt_mul (law.posAt_mul posM posM) negK)
      (law.nonnegAt_of (law.nonnegAt_add
        (law.nonnegAt_sub (vars := vars) (a := e1.square) (b := m.square.mul k)
          (cap.right.right right far))
        (law.nonnegAt_square e1)) Omega.rfl)))

/-- In a linearly ordered commutative ring whose positive elements have inverses, let `0 ≤ t`.
Nonnegative readings `a` and `b` with `a - b = d` extend to a nonnegative five-point form with both
transported points exactly when `d²` satisfies the three-case bound in `t`; both sides fail when
`t > 1`. The carrier `A` lies in `Type`, not in an arbitrary universe. -/
theorem exists_transported_readings_iff_cap (law : o.Laws) (inv : PositiveInverses o) (t d : A)
    (ht : o.le o.ring.zero t) :
    Iff (TransportedReadings o t d) (TransportedCap o t (o.ring.square d)) :=
  Iff.intro (fun h => (readings_iff_cap law inv t d ht (le_one_of_readings law h)).mp h)
    (fun h => (readings_iff_cap law inv t d ht (le_one_of_cap law h)).mpr h)

end Omega.OrderedRingOps
