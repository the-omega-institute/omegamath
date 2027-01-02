/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Bounds

/-!
Omega original.

Increments of the arctangent in rational numbers. For slopes `x ≤ y` with `1 + x y > 0` the number
`z = (y - x) / (1 + x y)` is the tangent of the angle between the two directions, so that the
arctangent grows from `x` to `y` by a number between `z - z³ / 3` and `z`. A rational function has
increments within these bounds, up to an excess `η`, as soon as the increments over the parts of a
subdivision have them, because the bounds are compatible with the addition theorem.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

/-- The number one third. -/
def oneThird : FiniteRatio := ⟨Int.one, Nat.one.succ⟩

/-- Three thirds are one. -/
theorem oneThird_add : Equivalent ((oneThird.add oneThird).add oneThird) one := Omega.rfl

/-- One third is nonnegative. -/
theorem oneThird_nonneg : Le zero oneThird :=
  FiniteRatio.zero_le_iff_num_nonneg.mpr (Int.NonNeg.mk Nat.one)

/-- The number `z - z³ / 3`, a lower bound of the arctangent of `z ≥ 0`. -/
def arctanBelow (z : FiniteRatio) : FiniteRatio := (z.sub (((z.mul z).mul z).mul oneThird))

/-- The tangent `(y - x) / (1 + x y)` of the angle between the directions with the slopes `x` and
`y`. -/
def tangentBetween (x y : FiniteRatio) : FiniteRatio := ((y.sub x).mul (one.add (x.mul y)).inv)

variable {x s y Z w W : FiniteRatio}

/-- The defining equation of the tangent between two slopes. -/
theorem tangentBetween_mul (h : Lt zero (one.add (x.mul y))) :
    Equivalent ((tangentBetween x y).mul (one.add (x.mul y))) (y.sub x) :=
  let d := (one.add (x.mul y))
  (eqv_of_certificate (mul_congr (equivalent_refl (y.sub x)) (FiniteRatio.mul_inv_cancel_of_ne
      (FiniteRatio.ne_zero_of_pos h))) (prove rationalRing rationalRingLaws (.cons y (.cons x (.cons
      d.inv (.cons d (Variables.nil rationalRing))))) (.add (.mul (.mul (.sub e0 e1) e2) e3)
      (.mul (.sub e0 e1) .one)) (.add (.sub e0 e1) (.mul (.sub e0 e1) (.mul e3 e2))) rfl))

/-- For `x ≤ y` the tangent between the slopes is nonnegative. -/
theorem tangentBetween_nonneg (h : Lt zero (one.add (x.mul y))) (l : Le x y) :
    Le zero (tangentBetween x y) :=
  mul_nonneg (FiniteRatio.sub_nonneg_iff.mpr l) (FiniteRatio.inv_nonneg h.left)

/-- For `x ≤ s ≤ y` with `1 + x y > 0` also `1 + x s` and `1 + s y` are positive. -/
theorem between_pos (l₁ : Le x s) (l₂ : Le s y) (h : Lt zero (one.add (x.mul y))) :
    And (Lt zero (one.add (x.mul s))) (Lt zero (one.add (s.mul y))) :=
  have positive {p : FiniteRatio} (hp : Le zero p) : Lt zero (one.add p) :=
    FiniteRatio.lt_of_lt_of_le FiniteRatio.zero_lt_one
      (le_of_certificate hp (prove rationalRing rationalRingLaws (.cons p (Variables.nil
          rationalRing)) (.add .one e0) (.add (.add .one e0) .zero) rfl))
  And.intro
    ((FiniteRatio.le_total zero x).elim
      (fun hx => positive (mul_nonneg hx (le_trans hx l₁)))
      (fun hx => FiniteRatio.lt_of_lt_of_le h (add_le_add (le_refl one)
        (FiniteRatio.mul_le_mul_of_nonpos_left hx l₂))))
    ((FiniteRatio.le_total zero y).elim
      (fun hy => FiniteRatio.lt_of_lt_of_le h (add_le_add (le_refl one)
        (mul_le_mul_of_nonneg_right hy l₁)))
      (fun hy => positive (le_trans (mul_nonneg (FiniteRatio.neg_nonneg hy)
          (FiniteRatio.neg_nonneg (le_trans l₂ hy)))
        (le_of_equivalent (prove rationalRing rationalRingLaws (.cons y (.cons s (Variables.nil
            rationalRing))) (.mul (.neg e0) (.neg e1)) (.mul e1 e0) rfl)))))

/-- **The addition theorem of the tangent.** If `1 + x s`, `1 + s y` and `1 + x y` are positive, the
tangents `Z` from `x` to `s`, `w` from `s` to `y` and `W` from `x` to `y` satisfy
`Z + w = W (1 - Z w)`. -/
theorem tangentBetween_add (hp : Lt zero (one.add (x.mul s))) (hq : Lt zero (one.add (s.mul y)))
    (hr : Lt zero (one.add (x.mul y))) :
    Equivalent ((tangentBetween x s).add (tangentBetween s y))
      ((tangentBetween x y).mul (one.sub ((tangentBetween x s).mul (tangentBetween s y)))) :=
  let Z := tangentBetween x s
  let w := tangentBetween s y
  let W := tangentBetween x y
  let p := (one.add (x.mul s))
  let q := (one.add (s.mul y))
  let r := (one.add (x.mul y))
  have eZ : Equivalent (Z.mul p) (s.sub x) := tangentBetween_mul hp
  have ew : Equivalent (w.mul q) (y.sub s) := tangentBetween_mul hq
  have eW : Equivalent (W.mul r) (y.sub x) := tangentBetween_mul hr
  have positive := FiniteRatio.mul_pos (FiniteRatio.mul_pos hp hq) hr
  have left : Equivalent (((p.mul q).mul r).mul (Z.add w)) (((s.sub x).mul (q.mul r)).add
      ((y.sub s).mul (p.mul r))) :=
    eqv_of_certificate (add_congr (mul_congr eZ (equivalent_refl (q.mul r))) (mul_congr ew
        (equivalent_refl (p.mul r)))) (prove rationalRing rationalRingLaws (.cons p (.cons q (.cons
        r (.cons Z (.cons w (.cons s (.cons x (.cons y (Variables.nil rationalRing)))))))))
        (.add (.mul (.mul (.mul e0 e1) e2) (.add e3 e4)) (.add (.mul (.sub e5 e6) (.mul e1 e2))
        (.mul (.sub e7 e5) (.mul e0 e2)))) (.add (.add (.mul (.sub e5 e6) (.mul e1 e2))
        (.mul (.sub e7 e5) (.mul e0 e2))) (.add (.mul (.mul e3 e0) (.mul e1 e2)) (.mul (.mul e4 e1)
        (.mul e0 e2)))) rfl)
  have right : Equivalent (((p.mul q).mul r).mul (W.mul (one.sub (Z.mul w))))
      (((y.sub x).mul (p.mul q)).sub (((y.sub x).mul (s.sub x)).mul (y.sub s))) :=
    eqv_of_certificate (add_congr (mul_congr eW (equivalent_refl (p.mul q))) (equivalent_symm
        (mul_congr (mul_congr eW eZ) ew))) (prove rationalRing rationalRingLaws (.cons p (.cons q
        (.cons r (.cons W (.cons Z (.cons w (.cons y (.cons x (.cons s (Variables.nil
        rationalRing)))))))))) (.add (.mul (.mul (.mul e0 e1) e2) (.mul e3 (.sub .one (.mul e4
        e5)))) (.add (.mul (.sub e6 e7) (.mul e0 e1)) (.mul (.mul (.mul e3 e2) (.mul e4 e0))
        (.mul e5 e1)))) (.add (.sub (.mul (.sub e6 e7) (.mul e0 e1)) (.mul (.mul (.sub e6 e7)
        (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) e7))
        (.sub e6 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
        (.add (.mul (.mul e3 e2) (.mul e0 e1)) (.mul (.mul (.sub e6 e7)
        (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) e7))
        (.sub e6 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
        rfl)
  FiniteRatio.mul_left_cancel (FiniteRatio.ne_zero_of_pos positive)
    (equivalent_trans left (equivalent_trans
      (prove rationalRing rationalRingLaws (.cons s (.cons x (.cons y (Variables.nil
          rationalRing)))) (.add (.mul (.sub e0 e1) (.mul (.add .one (.mul e0 e2)) (.add .one
          (.mul e1 e2)))) (.mul (.sub e2 e0) (.mul (.add .one (.mul e1 e0)) (.add .one (.mul e1
          e2))))) (.sub (.mul (.sub e2 e1) (.mul (.add .one (.mul e1 e0)) (.add .one (.mul e0 e2))))
          (.mul (.mul (.sub e2 e1) (.sub e0 e1)) (.sub e2 e0))) rfl)
      (equivalent_symm right)))

/-- The tangent of a sum of two angles is at least the sum of the tangents. -/
theorem tangent_sum_le (hZ : Le zero Z) (hw : Le zero w) (hW : Le zero W)
    (e : Equivalent (Z.add w) (W.mul (one.sub (Z.mul w)))) : Le (Z.add w) W :=
  le_of_certificate (add_le_add (le_of_equivalent e) (mul_nonneg hW (mul_nonneg hZ hw))) (prove
      rationalRing rationalRingLaws (.cons Z (.cons w (.cons W (Variables.nil rationalRing))))
      (.add (.add e0 e1) (.add (.mul e2 (.sub .one (.mul e0 e1))) (.mul e2 (.mul e0 e1)))) (.add e2
      (.add (.add e0 e1) .zero)) rfl)

/-- The lower bound `z - z³ / 3` grows by at most the tangent of the added angle. -/
theorem arctanBelow_step (hZ : Le zero Z) (hw : Le zero w) (hW : Le zero W)
    (e : Equivalent (Z.add w) (W.mul (one.sub (Z.mul w)))) :
    Le (arctanBelow W) ((arctanBelow Z).add w) :=
  have gap : Le zero (W.sub Z) := le_of_certificate (add_le_add (tangent_sum_le hZ hw hW e) hw)
      (prove rationalRing rationalRingLaws (.cons W (.cons w (.cons Z (Variables.nil
      rationalRing)))) (.add .zero (.add e0 e1)) (.add (.sub e0 e2) (.add (.add e2 e1) .zero)) rfl)
  have hp : Le zero (W.mul Z) := mul_nonneg hW hZ
  have positive : Lt zero (one.add (W.mul Z)) :=
    FiniteRatio.lt_of_lt_of_le FiniteRatio.zero_lt_one (le_of_certificate hp (prove rationalRing
        rationalRingLaws (.cons W (.cons Z (Variables.nil rationalRing))) (.add .one (.mul e0 e1))
        (.add (.add .one (.mul e0 e1)) .zero) rfl))
  have rest : Le zero (((W.sub Z).mul (((W.sub Z).mul (W.sub Z)).add ((W.mul Z).mul (((W.mul W).add
      (W.mul Z)).add (Z.mul Z))))).mul oneThird) :=
    mul_nonneg (mul_nonneg gap (add_nonneg (square_nonneg _) (mul_nonneg hp
      (add_nonneg (add_nonneg (square_nonneg W) hp) (square_nonneg Z))))) oneThird_nonneg
  let m := ((W.sub Z).mul (W.mul Z))
  FiniteRatio.le_of_mul_le_mul_left positive
    (le_of_certificate (add_le_add rest (add_le_add (ge_of_equivalent e) (ge_of_equivalent
        (mul_congr (equivalent_refl m) oneThird_add)))) (prove rationalRing rationalRingLaws (.cons
        W (.cons Z (.cons oneThird (.cons w (Variables.nil rationalRing))))) (.add (.mul (.add .one
        (.mul e0 e1)) (.sub e0 (.mul (.mul (.mul e0 e0) e0) e2))) (.add (.mul (.mul (.sub e0 e1)
        (.add (.mul (.sub e0 e1) (.sub e0 e1)) (.mul (.mul e0 e1) (.add (.add (.mul e0 e0) (.mul e0
        e1)) (.mul e1 e1))))) e2) (.add (.add e1 e3) (.mul (.mul (.sub e0 e1) (.mul e0 e1))
        (.add (.add e2 e2) e2))))) (.add (.mul (.add .one (.mul e0 e1)) (.add (.sub e1
        (.mul (.mul (.mul e1 e1) e1) e2)) e3)) (.add .zero (.add (.mul e0 (.sub .one (.mul e1 e3)))
        (.mul (.mul (.sub e0 e1) (.mul e0 e1)) .one)))) rfl))

/-- For `z ≥ 0` the lower bound `z - z³ / 3` is at most `z`. -/
theorem arctanBelow_le (hZ : Le zero Z) : Le (arctanBelow Z) Z :=
  le_of_certificate (mul_nonneg (mul_nonneg (mul_nonneg hZ hZ) hZ) oneThird_nonneg) (prove
      rationalRing rationalRingLaws (.cons Z (.cons oneThird (Variables.nil rationalRing)))
      (.add (.sub e0 (.mul (.mul (.mul e0 e0) e0) e1)) (.mul (.mul (.mul e0 e0) e0) e1)) (.add e0
      .zero) rfl)

/-! ### Increments -/

/-- The increment of a function from the value `p` at `x` to the value `q` at `y` is at least zero
and at most `y - x`. If `1 + x y > 0` and `z` is the tangent between `x` and `y`, the increment is
at least `z - z³ / 3` and at most `z + η`. The increments of the arctangent lie within these bounds
for `η = 0`. The number `η` bounds the excess of one increment over `z`. -/
def ArctanIncrement (η x p y q : FiniteRatio) : Prop :=
  And (And (Le zero (q.sub p)) (Le (q.sub p) (y.sub x)))
    (Lt zero (one.add (x.mul y)) → And (Le (arctanBelow (tangentBetween x y)) (q.sub p))
      (Le (q.sub p) ((tangentBetween x y).add η)))

variable {η p q r : FiniteRatio}

/-- **Increments over two parts.** If a function has an increment within `η` from `x` to `s`, and
its increment from `s` to `y` is the tangent between `s` and `y`, where `s` and `y` have the same
sign, then it has an increment within `η` from `x` to `y`. -/
theorem ArctanIncrement.extend (h : ArctanIncrement η x p s q) (l₁ : Le x s) (l₂ : Le s y)
    (same : Le zero (s.mul y)) (e : Equivalent (r.sub q) (tangentBetween s y)) :
    ArctanIncrement η x p y r :=
  let w := tangentBetween s y
  have hq : Lt zero (one.add (s.mul y)) := FiniteRatio.lt_of_lt_of_le FiniteRatio.zero_lt_one
    (le_of_certificate same (prove rationalRing rationalRingLaws (.cons s (.cons y (Variables.nil
        rationalRing))) (.add .one (.mul e0 e1)) (.add (.add .one (.mul e0 e1)) .zero) rfl))
  have hw : Le zero w := tangentBetween_nonneg hq l₂
  have short : Le w (y.sub s) := le_of_certificate (add_le_add (le_of_equivalent (tangentBetween_mul
      hq)) (mul_nonneg hw same)) (prove rationalRing rationalRingLaws (.cons w (.cons y (.cons s
      (Variables.nil rationalRing)))) (.add e0 (.add (.sub e1 e2) (.mul e0 (.mul e2 e1))))
      (.add (.sub e1 e2) (.add (.mul e0 (.add .one (.mul e2 e1))) .zero)) rfl)
  And.intro
    (And.intro (le_of_certificate (add_le_add h.left.left (add_le_add hw (ge_of_equivalent e)))
        (prove rationalRing rationalRingLaws (.cons q (.cons p (.cons w (.cons r (Variables.nil
        rationalRing))))) (.add .zero (.add (.sub e0 e1) (.add e2 (.sub e3 e0)))) (.add (.sub e3 e1)
        (.add .zero (.add .zero e2))) rfl))
      (le_of_certificate (add_le_add h.left.right (add_le_add short (le_of_equivalent e))) (prove
          rationalRing rationalRingLaws (.cons r (.cons p (.cons s (.cons x (.cons y (.cons w (.cons
          q (Variables.nil rationalRing)))))))) (.add (.sub e0 e1) (.add (.sub e2 e3) (.add (.sub e4
          e2) e5))) (.add (.sub e4 e3) (.add (.sub e6 e1) (.add e5 (.sub e0 e6)))) rfl)))
    (fun hr =>
      let Z := tangentBetween x s
      let W := tangentBetween x y
      have hp := (between_pos l₁ l₂ hr).left
      have hZ : Le zero Z := tangentBetween_nonneg hp l₁
      have hW : Le zero W := tangentBetween_nonneg hr (le_trans l₁ l₂)
      have sum := tangentBetween_add hp hq hr
      have before := h.right hp
      And.intro
        (le_of_certificate (add_le_add (arctanBelow_step hZ hw hW sum) (add_le_add before.left
            (ge_of_equivalent e))) (prove rationalRing rationalRingLaws (.cons (arctanBelow W)
            (.cons (arctanBelow Z) (.cons w (.cons q (.cons p (.cons r (Variables.nil
            rationalRing))))))) (.add e0 (.add (.add e1 e2) (.add (.sub e3 e4) (.sub e5 e3))))
            (.add (.sub e5 e4) (.add e0 (.add e1 e2))) rfl))
        (le_of_certificate (add_le_add (tangent_sum_le hZ hw hW sum) (add_le_add before.right
            (le_of_equivalent e))) (prove rationalRing rationalRingLaws (.cons r (.cons p (.cons W
            (.cons Z (.cons η (.cons w (.cons q (Variables.nil rationalRing)))))))) (.add (.sub e0
            e1) (.add e2 (.add (.add e3 e4) e5))) (.add (.add e2 e4) (.add (.add e3 e5)
            (.add (.sub e6 e1) (.sub e0 e6)))) rfl)))

end Omega.GridScheme
