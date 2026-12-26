/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.FiniteRatio.Order
public import OmegaMath.Algebra.QuadraticExt.Polynomial

/-!
Omega original.

The bound `κ(x, y) ≤ 1` for normalized symmetric readings with values in the exact finite
ratios, read off from the nonnegativity of their two-point forms.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteRatio

open Omega.Polynomial

variable {X : Sort u} (κ : X → X → FiniteRatio)

/-- The two-point form `c² κ(x,x) + c d κ(x,y) + d c κ(y,x) + d² κ(y,y)` at the weights
`c` and `d`. -/
def pairForm (x y : X) (c d : FiniteRatio) : FiniteRatio :=
  (((c.mul c).mul (κ x x)).add ((c.mul d).mul (κ x y))).add
    (((d.mul c).mul (κ y x)).add ((d.mul d).mul (κ y y)))

/-- At the weights `1` and `-1` the two-point form is `(κ(x,x) + κ(y,y)) - (κ(x,y) + κ(y,x))`. -/
theorem pairForm_one_neg_one (x y : X) :
    Equivalent (pairForm κ x y one one.neg)
      (((κ x x).add (κ y y)).sub ((κ x y).add (κ y x))) :=
  prove rationalRing rationalRingLaws
    (.cons (κ x x) (.cons (κ x y) (.cons (κ y x) (.cons (κ y y) (Variables.nil rationalRing)))))
    (.add (.add (.mul (.mul .one .one) e0) (.mul (.mul .one (.neg .one)) e1))
      (.add (.mul (.mul (.neg .one) .one) e2) (.mul (.mul (.neg .one) (.neg .one)) e3)))
    (.sub (.add e0 e3) (.add e1 e2)) rfl

/-- The two-point form at the weights `1` and `-1` is nonnegative exactly when
`κ(x,y) + κ(y,x) ≤ κ(x,x) + κ(y,y)`. -/
theorem pairForm_one_neg_one_nonneg_iff (x y : X) :
    Iff (Le zero (pairForm κ x y one one.neg))
      (Le ((κ x y).add (κ y x)) ((κ x x).add (κ y y))) :=
  have value := pairForm_one_neg_one κ x y
  Iff.intro
    (fun h => sub_nonneg_iff.mp (le_congr (equivalent_refl zero) value h))
    (fun h => le_congr (equivalent_refl zero) (equivalent_symm value) (sub_nonneg_iff.mpr h))

/-- A sum of two equal ratios is at most a sum of two equal ratios exactly when the summands are
so ordered. -/
theorem add_self_le_add_self_iff {a b : FiniteRatio} : Iff (Le (a.add a) (b.add b)) (Le a b) :=
  Iff.intro
    (fun h => (le_total a b).elim (fun direct => direct) (fun back =>
      le_of_add_le_add_left (z := b) (le_trans (add_le_add_right back a) h)))
    (fun h => add_le_add h h)

/-- For a symmetric pair of readings with `κ(x,x) = κ(y,y) = 1`, the two-point form at the
weights `1` and `-1` is nonnegative exactly when `κ(x,y) ≤ 1`. -/
theorem kappa_le_one_iff (x y : X) (hx : Equivalent (κ x x) one) (hy : Equivalent (κ y y) one)
    (symm : Equivalent (κ x y) (κ y x)) :
    Iff (Le zero (pairForm κ x y one one.neg)) (Le (κ x y) one) :=
  have cross : Equivalent ((κ x y).add (κ y x)) ((κ x y).add (κ x y)) :=
    add_congr (equivalent_refl (κ x y)) (equivalent_symm symm)
  have diagonal : Equivalent ((κ x x).add (κ y y)) (one.add one) := add_congr hx hy
  (pairForm_one_neg_one_nonneg_iff κ x y).trans (Iff.intro
    (fun h => add_self_le_add_self_iff.mp (le_congr cross diagonal h))
    (fun h => le_congr (equivalent_symm cross) (equivalent_symm diagonal)
      (add_self_le_add_self_iff.mpr h)))

/-- A symmetric reading with `κ(x,x) = 1` whose two-point forms at the weights `1` and `-1` are
nonnegative satisfies `κ(x,y) ≤ 1`. -/
theorem kappa_le_one (unit : ∀ x, Equivalent (κ x x) one)
    (symm : ∀ x y, Equivalent (κ x y) (κ y x))
    (form : ∀ x y, Le zero (pairForm κ x y one one.neg)) (x y : X) : Le (κ x y) one :=
  (kappa_le_one_iff κ x y (unit x) (unit y) (symm x y)).mp (form x y)

private theorem pairForm_normalized (x y : X) (c d : FiniteRatio)
    (hx : Equivalent (κ x x) one) (hy : Equivalent (κ y y) one)
    (symm : Equivalent (κ x y) (κ y x)) :
    Equivalent ((pairForm κ x y c d).add (pairForm κ x y c d))
      (((one.sub (κ x y)).mul (c.sub d).square).add
        ((one.add (κ x y)).mul (c.add d).square)) :=
  let k := κ x y
  let normal := (((c.mul c).mul one).add ((c.mul d).mul k)).add
    (((d.mul c).mul k).add ((d.mul d).mul one))
  have replace : Equivalent (pairForm κ x y c d) normal :=
    add_congr (add_congr (mul_congr (equivalent_refl _) hx) (equivalent_refl _))
      (add_congr (mul_congr (equivalent_refl _) (equivalent_symm symm))
        (mul_congr (equivalent_refl _) hy))
  let form := Expr.add (.add (.mul (.mul e1 e1) .one) (.mul (.mul e1 e2) e0))
    (.add (.mul (.mul e2 e1) e0) (.mul (.mul e2 e2) .one))
  equivalent_trans (add_congr replace replace)
    (prove rationalRing rationalRingLaws
      (.cons k (.cons c (.cons d (Variables.nil rationalRing)))) (.add form form)
      (.add (.mul (.sub .one e0) (Expr.square (.sub e1 e2)))
        (.mul (.add .one e0) (Expr.square (.add e1 e2)))) rfl)

/-- The two-point form at the weights `e0`, `e1` with the values `p`, `q`, `r`, `s`. -/
private def formExpr (p q r s : Expr) : Expr :=
  .add (.add (.mul (.mul e0 e0) p) (.mul (.mul e0 e1) q))
    (.add (.mul (.mul e1 e0) r) (.mul (.mul e1 e1) s))

private theorem nonneg_of_double {a : FiniteRatio} (h : Le zero (a.add a)) : Le zero a :=
  add_self_le_add_self_iff.mp
    (le_congr (equivalent_symm (rationalRingLaws.add_zero zero)) (equivalent_refl _) h)

private theorem square_nonneg (a : FiniteRatio) : Le zero a.square :=
  zero_le_iff_num_nonneg.mpr (Int.square_nonneg a.num)

/-- For a symmetric pair of readings with `κ(x,x) = κ(y,y) = 1`, the two-point form is
nonnegative at all weights exactly when `-1 ≤ κ(x,y) ≤ 1`. -/
theorem pairForm_nonneg_iff (x y : X) (hx : Equivalent (κ x x) one)
    (hy : Equivalent (κ y y) one) (symm : Equivalent (κ x y) (κ y x)) :
    Iff (∀ c d, Le zero (pairForm κ x y c d)) (And (Le one.neg (κ x y)) (Le (κ x y) one)) :=
  let k := κ x y
  have shift : Equivalent (k.sub one.neg) (one.add k) :=
    prove rationalRing rationalRingLaws (.cons k (Variables.nil rationalRing))
      (.sub e0 (.neg .one)) (.add .one e0) rfl
  have equal : Equivalent (((one.sub k).mul (one.sub one).square).add
      ((one.add k).mul (one.add one).square))
      (((one.add k).add (one.add k)).add ((one.add k).add (one.add k))) :=
    prove rationalRing rationalRingLaws (.cons k (Variables.nil rationalRing))
      (.add (.mul (.sub .one e0) (Expr.square (.sub .one .one)))
        (.mul (.add .one e0) (Expr.square (.add .one .one))))
      (.add (.add (.add .one e0) (.add .one e0)) (.add (.add .one e0) (.add .one e0))) rfl
  Iff.intro
    (fun h => And.intro
      (sub_nonneg_iff.mp (le_congr (equivalent_refl zero) (equivalent_symm shift)
        (nonneg_of_double (nonneg_of_double
          (le_congr (equivalent_refl zero)
            (equivalent_trans (pairForm_normalized κ x y one one hx hy symm) equal)
            (le_congr (rationalRingLaws.add_zero zero) (equivalent_refl _)
              (add_le_add (h one one) (h one one))))))))
      ((kappa_le_one_iff κ x y hx hy symm).mp (h one one.neg)))
    (fun h c d => nonneg_of_double
      (le_congr (rationalRingLaws.add_zero zero)
        (equivalent_symm (pairForm_normalized κ x y c d hx hy symm))
        (add_le_add (mul_nonneg (sub_nonneg_iff.mpr h.right) (square_nonneg (c.sub d)))
          (mul_nonneg (le_congr (equivalent_refl zero) shift (sub_nonneg_iff.mpr h.left))
            (square_nonneg (c.add d))))))

private def skewReading (x y : Bool) : FiniteRatio :=
  Bool.rec (motive := fun _ => FiniteRatio)
    (Bool.rec (motive := fun _ => FiniteRatio) one (one.add one) y)
    (Bool.rec (motive := fun _ => FiniteRatio) zero one y) x

private theorem skew_square (c d : FiniteRatio) (p q r s : Expr)
    (h : Eq (balance (formExpr p q r s) (Expr.square (.add e0 e1)))
      (balance (Expr.square (.add e0 e1)) (formExpr p q r s))) :
    Le zero (eval rationalRing (.cons c (.cons d (Variables.nil rationalRing)))
      (formExpr p q r s)) :=
  le_congr (equivalent_refl zero)
    (equivalent_symm (prove rationalRing rationalRingLaws
      (.cons c (.cons d (Variables.nil rationalRing))) (formExpr p q r s)
      (Expr.square (.add e0 e1)) h))
    (square_nonneg (c.add d))

private theorem skewReading_form (x y : Bool) (c d : FiniteRatio) :
    Le zero (pairForm skewReading x y c d) :=
  Bool.rec (motive := fun x => Le zero (pairForm skewReading x y c d))
    (Bool.rec (motive := fun y => Le zero (pairForm skewReading .false y c d))
      (skew_square c d .one .one .one .one rfl) (skew_square c d .one .two .zero .one rfl) y)
    (Bool.rec (motive := fun y => Le zero (pairForm skewReading .true y c d))
      (skew_square c d .one .zero .two .one rfl) (skew_square c d .one .one .one .one rfl) y) x

/-- Symmetry cannot be dropped: some reading on two points has `κ(x,x) = 1` and nonnegative
two-point forms at all weights but takes a value that is not at most `1`. -/
theorem kappa_le_one_needs_symmetry :
    Exists fun κ : Bool → Bool → FiniteRatio =>
      And (∀ x, Equivalent (κ x x) one)
        (And (∀ x y c d, Le zero (pairForm κ x y c d))
          (Not (Le (κ .false .true) one))) :=
  Exists.intro skewReading (And.intro
    (fun x => Bool.rec (motive := fun x => Equivalent (skewReading x x) one)
      (equivalent_refl one) (equivalent_refl one) x)
    (And.intro skewReading_form (lt_iff_not_le.mp (lt_add_of_pos zero_lt_one one))))

end Omega.FiniteRatio
