/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Basic
public import OmegaInit.Data.Int.Lemmas
public import OmegaMath.Algebra.QuadraticExt.Polynomial
public import OmegaMath.Algebra.BigOperators.RangeRing

/-!
Omega original.

The leapfrog scheme of the inhomogeneous wave equation with equal steps in time and place,
`e(n + 2, j) = e(n + 1, j + 1) + e(n + 1, j - 1) - e(n, j) + s(n + 1, j)`, over any commutative
ring. Its solution is a sum of initial values and sources over the backward cone of the grid point.
A second form, d'Alembert's formula, uses the two outer initial values and the initial velocity.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)

variable {A : Type} {relation : A → A → Prop}

/-- The equation of the scheme with centre `(n + 1, j)`: the new value is the sum of the two
neighbours minus the old value plus the source at the centre. -/
def WaveStep (r : CommRingOps A relation) (e s : Nat → Int → A) (n : Nat) (j : Int) : Prop :=
  r.eqv (e n.succ.succ j)
    (r.add (r.sub (r.add (e n.succ (j.add Int.one)) (e n.succ (j.sub Int.one))) (e n j)) (s n.succ
        j))

/-- The place `j + l - (2 k + 1)`. For `k < l` these are the `l` places `j + l - 1`, `j + l - 3`,
..., `j - l + 1`. -/
def conePlace (j : Int) (l k : Nat) : Int :=
  (j.add (Int.ofNat l)).sub (Int.ofNat (k.add k).succ)

/-- The sum of `f` over the `l` places `j + l - 1`, `j + l - 3`, ..., `j - l + 1`. -/
def row (r : CommRingOps A relation) (f : Int → A) (j : Int) (l : Nat) : A :=
  sumRange r.zero r.add (fun k => f (conePlace j l k)) l

/-! ### Places -/

/-- One step to the right of `j`, the row with one place less has the same places. -/
theorem conePlace_right (j : Int) (l k : Nat) :
    Eq (conePlace j l.succ k) (conePlace (j.add Int.one) l k) :=
  prove intRing intRingLaws (.cons j (.cons (Int.ofNat l) (.cons (Int.ofNat k) (Variables.nil
      intRing)))) (.sub (.add e0 (.add e1 .one)) (.add (.add e2 e2) .one)) (.sub (.add (.add e0
      .one) e1) (.add (.add e2 e2) .one)) rfl

/-- The last place of the row with `l + 1` places is `j - l`. -/
theorem conePlace_last (j : Int) (l : Nat) :
    Eq (conePlace j l.succ l) (j.sub (Int.ofNat l)) :=
  prove intRing intRingLaws (.cons j (.cons (Int.ofNat l) (Variables.nil intRing))) (.sub (.add e0
      (.add e1 .one)) (.add (.add e1 e1) .one)) (.sub e0 e1) rfl

/-- The place to the right of the first place of a row. -/
theorem conePlace_first (j : Int) (l : Nat) :
    Eq ((conePlace j l Nat.zero).add Int.one) (j.add (Int.ofNat l)) :=
  prove intRing intRingLaws (.cons j (.cons (Int.ofNat l) (Variables.nil intRing)))
      (.add (.sub (.add e0 e1) (.add (.add .zero .zero) .one)) .one) (.add e0 e1) rfl

/-- The right neighbours of the later places of a row. -/
theorem conePlace_next (j : Int) (l k : Nat) :
    Eq ((conePlace j l.succ k.succ).add Int.one) (conePlace j l k) :=
  prove intRing intRingLaws (.cons j (.cons (Int.ofNat l) (.cons (Int.ofNat k) (Variables.nil
      intRing)))) (.add (.sub (.add e0 (.add e1 .one)) (.add (.add (.add e2 .one) (.add e2 .one))
      .one)) .one) (.sub (.add e0 e1) (.add (.add e2 e2) .one)) rfl

/-- The left neighbours of the places of a row. -/
theorem conePlace_prev (j : Int) (l k : Nat) :
    Eq ((conePlace j l.succ k).sub Int.one) (conePlace j l k) :=
  prove intRing intRingLaws (.cons j (.cons (Int.ofNat l) (.cons (Int.ofNat k) (Variables.nil
      intRing)))) (.sub (.sub (.add e0 (.add e1 .one)) (.add (.add e2 e2) .one)) .one)
      (.sub (.add e0 e1) (.add (.add e2 e2) .one)) rfl

section Ring

variable {r : CommRingOps A relation} (law : r.Laws)
include law

private theorem eqv_of_eq {a b : A} (h : Eq a b) : r.eqv a b :=
  Eq.subst (motive := r.eqv a) h (law.refl a)

/-- A function of equal places has equal values. -/
theorem same_place (f : Int → A) {i j : Int} (h : Eq i j) : r.eqv (f i) (f j) :=
  eqv_of_eq law (congrArg f h)

/-- An equality `a = b` follows from an equality `x = y` and the identity `a + y = b + x`. -/
theorem eqv_of_sum {a b x y : A} (h : r.eqv x y)
    (e : r.eqv (r.add a y) (r.add b x)) : r.eqv a b :=
  law.add_left_cancel (law.trans (law.add_comm y a) (law.trans e
    (law.trans (law.add_comm b x) (law.add_congr h (law.refl b)))))

/-! ### Rows -/

/-- Rows of equal functions are equal. -/
theorem row_congr {f g : Int → A} (h : ∀ i, r.eqv (f i) (g i)) (j : Int) (l : Nat) :
    r.eqv (row r f j l) (row r g j l) :=
  RangeRing.sum_congr r law _ _ (fun k => h (conePlace j l k)) l

/-- A row with `l + 1` places is the row with `l` places one step to the right and the value at
the left end `j - l`. -/
theorem row_succ (f : Int → A) (j : Int) (l : Nat) :
    r.eqv (row r f j l.succ) (r.add (row r f (j.add Int.one) l) (f (j.sub (Int.ofNat l)))) :=
  law.add_congr (RangeRing.sum_congr r law _ _ (fun k => same_place law f (conePlace_right j l k))
      l)
    (same_place law f (conePlace_last j l))

/-- The row of the right neighbours has the first value `f(j + l + 1)` and then the row with one
place less. -/
theorem row_next (f : Int → A) (j : Int) (l : Nat) :
    r.eqv (row r (fun i => f (i.add Int.one)) j l.succ)
      (r.add (f (j.add (Int.ofNat l.succ))) (row r f j l)) :=
  law.trans (RangeRing.sum_succ_head r law _ l)
    (law.add_congr (same_place law f (conePlace_first j l.succ))
      (RangeRing.sum_congr r law _ _ (fun k => same_place law f (conePlace_next j l k)) l))

/-- The row of the left neighbours is the row with one place less and then the last value
`f(j - l - 1)`. -/
theorem row_prev (f : Int → A) (j : Int) (l : Nat) :
    r.eqv (row r (fun i => f (i.sub Int.one)) j l.succ)
      (r.add (row r f j l) (f (j.sub (Int.ofNat l.succ)))) :=
  law.add_congr (RangeRing.sum_congr r law _ _ (fun k => same_place law f (conePlace_prev j l k)) l)
    (same_place law f ((prove intRing intRingLaws (.cons j (.cons (Int.ofNat l) (Variables.nil
        intRing))) (.sub (.sub (.add e0 (.add e1 .one)) (.add (.add e1 e1) .one)) .one) (.sub e0
        (.add e1 .one)) rfl)))

/-- The row of a sum is the sum of the rows. -/
theorem row_add (f g : Int → A) (j : Int) (l : Nat) :
    r.eqv (row r (fun i => r.add (f i) (g i)) j l) (r.add (row r f j l) (row r g j l)) :=
  RangeRing.sum_add r law _ _ l

/-- The row of a difference is the difference of the rows. -/
theorem row_sub (f g : Int → A) (j : Int) (l : Nat) :
    r.eqv (row r (fun i => r.sub (f i) (g i)) j l) (r.sub (row r f j l) (row r g j l)) :=
  RangeRing.sum_sub r law _ _ l

/-! ### The cone formula -/

variable {e s : Nat → Int → A}

/-- The difference of a value and the old value to its right is carried unchanged to the left and
collects the sources on its way. -/
private theorem carried (n : Nat) : (∀ m, Nat.lt m n → ∀ i, WaveStep r e s m i) → ∀ j,
    r.eqv (e n.succ j) (r.add (e n (j.add Int.one)) (r.add (r.sub (e Nat.one (j.sub (Int.ofNat n)))
        (e Nat.zero ((j.sub (Int.ofNat n)).add Int.one))) (sumRange r.zero r.add (fun l => s (n.sub
        l) (j.sub (Int.ofNat l))) n))) :=
  Nat.rec (motive := fun n => (∀ m, Nat.lt m n → ∀ i, WaveStep r e s m i) → ∀ j,
      r.eqv (e n.succ j) (r.add (e n (j.add Int.one)) (r.add (r.sub (e Nat.one (j.sub (Int.ofNat
          n))) (e Nat.zero ((j.sub (Int.ofNat n)).add Int.one))) (sumRange r.zero r.add (fun l => s
          (n.sub l) (j.sub (Int.ofNat l))) n))))
    (fun _ j =>
      have here : Eq (j.sub (Int.ofNat Nat.zero)) j := Int.sub_zero j
      (eqv_of_sum law (law.add_congr (same_place law (e Nat.one) here.symm) (same_place law (fun i
          => e Nat.zero (i.add Int.one)) here)) (prove r law (.cons (e Nat.one j) (.cons (e Nat.one
          (j.sub (Int.ofNat Nat.zero))) (.cons (e Nat.zero (j.add Int.one)) (.cons (e Nat.zero
          ((j.sub (Int.ofNat Nat.zero)).add Int.one)) (Variables.nil r))))) (.add e0 (.add e1 e2))
          (.add (.add e2 (.add (.sub e1 e3) .zero)) (.add e0 e3)) rfl)))
    (fun n ih h j =>
      let left := (j.sub Int.one)
      let tail := sumRange r.zero r.add (fun l => s (n.sub l) (left.sub (Int.ofNat l))) n
      have back := ih (fun m hm => h m (Nat.lt_succ_of_lt hm)) left
      have step : r.eqv (e n.succ.succ j)
          (r.add (r.sub (r.add (e n.succ (j.add Int.one)) (e n.succ left)) (e n j)) (s n.succ j)) :=
        h n (Nat.lt_succ_self n) j
      have centre : Eq ((j.sub Int.one).add Int.one) j := Int.sub_add_cancel j Int.one
      have shift : ∀ l, Eq (left.sub (Int.ofNat l)) (j.sub (Int.ofNat l.succ)) := fun l =>
        prove intRing intRingLaws (.cons j (.cons (Int.ofNat l) (Variables.nil intRing)))
            (.sub (.sub e0 .one) e1) (.sub e0 (.add e1 .one)) rfl
      have sources : r.eqv
          (sumRange r.zero r.add (fun l => s (n.succ.sub l) (j.sub (Int.ofNat l))) n.succ)
          (r.add (s n.succ j) tail) :=
        law.trans (RangeRing.sum_succ_head r law _ n)
          (law.add_congr (same_place law (s n.succ) (Int.sub_zero j))
            (RangeRing.sum_congr r law _ _ (fun l => eqv_of_eq law
              (Eq.subst (motive := fun m => Eq (s (n.succ.sub l.succ) (j.sub (Int.ofNat l.succ)))
                  (s m (left.sub (Int.ofNat l)))) (Nat.succ_sub_succ n l)
                (congrArg (s (n.succ.sub l.succ)) (shift l).symm))) n))
      (eqv_of_sum law (law.add_congr step (law.add_congr back (law.add_congr (same_place law (e n)
          centre) (law.add_congr (same_place law (e Nat.one) (shift n)) (law.add_congr (same_place
          law (fun i => e Nat.zero (i.add Int.one)) (shift n).symm) (law.symm sources)))))) (prove r
          law (.cons (e n.succ.succ j) (.cons (e n.succ (j.add Int.one)) (.cons (e n.succ left)
          (.cons (e n j) (.cons (s n.succ j) (.cons (e n (left.add Int.one)) (.cons (e Nat.one
          (left.sub (Int.ofNat n))) (.cons (e Nat.zero ((left.sub (Int.ofNat n)).add Int.one))
          (.cons tail (.cons (e Nat.one (j.sub (Int.ofNat n.succ))) (.cons (sumRange r.zero r.add
          (fun l => s (n.succ.sub l) (j.sub (Int.ofNat l))) n.succ) (.cons (e Nat.zero
          ((j.sub (Int.ofNat n.succ)).add Int.one)) (Variables.nil r))))))))))))) (.add e0
          (.add (.add (.sub (.add e1 e2) e3) e4) (.add (.add e5 (.add (.sub e6 e7)
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) (.add e3
          (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
          (.add e7 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))))))) (.add (.add e1
          (.add (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero)))))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))) (.add e0 (.add e2 (.add e5 (.add e6
          (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))) (.add e4
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))) rfl)))
          n

/-- **The cone formula.** The value at time `n + 1` and place `j` is the sum of the `n + 1` values
at time one in the backward cone, minus the sum of the `n` values at time zero strictly inside the
cone, plus the sources: the time `n - l` contributes its `l + 1` values at the places `j - l`,
`j - l + 2`, ..., `j + l`. -/
theorem cone_formula (n : Nat) : (∀ m, Nat.lt m n → ∀ i, WaveStep r e s m i) → ∀ j,
    r.eqv (e n.succ j) (r.add (r.sub (row r (e Nat.one) j n.succ) (row r (e Nat.zero) j n))
        (sumRange r.zero r.add (fun l => row r (s (n.sub l)) j l.succ) n)) :=
  Nat.rec (motive := fun n => (∀ m, Nat.lt m n → ∀ i, WaveStep r e s m i) → ∀ j,
      r.eqv (e n.succ j) (r.add (r.sub (row r (e Nat.one) j n.succ) (row r (e Nat.zero) j n))
          (sumRange r.zero r.add (fun l => row r (s (n.sub l)) j l.succ) n)))
    (fun _ j => eqv_of_sum law (law.add_congr (same_place law (e Nat.one) (conePlace_last j
        Nat.zero).symm) (law.add_congr (same_place law (e Nat.one) (Int.sub_zero j).symm) (law.symm
        (law.zero_add _)))) (prove r law (.cons (e Nat.one j) (.cons (e Nat.one (conePlace j Nat.one
        Nat.zero)) (.cons (e Nat.one (j.sub (Int.ofNat Nat.zero))) (.cons (row r (e Nat.one) j
        Nat.one) (Variables.nil r))))) (.add e0 (.add e1 (.add e2 e3))) (.add (.add (.sub e3 .zero)
        .zero) (.add e2 (.add e0 e1))) rfl))
    (fun n ih h j =>
      let right := (j.add Int.one)
      let source := fun l => s (n.succ.sub l) (j.sub (Int.ofNat l))
      let inner := fun l => row r (s (n.succ.sub l)) right l
      have before := ih (fun m hm => h m (Nat.lt_succ_of_lt hm)) right
      have carry := carried law n.succ h j
      have place : Eq ((j.sub (Int.ofNat n.succ)).add Int.one) (j.sub (Int.ofNat n)) :=
        prove intRing intRingLaws (.cons j (.cons (Int.ofNat n) (Variables.nil intRing)))
            (.add (.sub e0 (.add e1 .one)) .one) (.sub e0 e1) rfl
      have split : r.eqv
          (sumRange r.zero r.add (fun l => row r (s (n.succ.sub l)) j l.succ) n.succ)
          (r.add (sumRange r.zero r.add inner n.succ) (sumRange r.zero r.add source n.succ)) :=
        law.trans (RangeRing.sum_congr r law _ _
            (fun l => row_succ law (s (n.succ.sub l)) j l) n.succ)
          (RangeRing.sum_add r law inner source n.succ)
      have drop : r.eqv (sumRange r.zero r.add inner n.succ)
          (sumRange r.zero r.add (fun l => row r (s (n.sub l)) right l.succ) n) :=
        law.trans (RangeRing.sum_succ_head r law inner n)
          (law.trans (law.zero_add _) (RangeRing.sum_congr r law _ _ (fun l => eqv_of_eq law
            (congrArg (fun m => row r (s m) right l.succ) (Nat.succ_sub_succ n l))) n))
      (eqv_of_sum law (law.add_congr carry (law.add_congr before (law.add_congr (law.symm (row_succ
          law (e Nat.one) j n.succ)) (law.add_congr (row_succ law (e Nat.zero) j n) (law.add_congr
          (same_place law (e Nat.zero) place.symm) (law.add_congr (law.symm drop) (law.symm
          split))))))) (prove r law (.cons (e n.succ.succ j) (.cons (e n.succ right) (.cons
          (e Nat.one (j.sub (Int.ofNat n.succ))) (.cons (e Nat.zero ((j.sub (Int.ofNat n.succ)).add
          Int.one)) (.cons (sumRange r.zero r.add source n.succ) (.cons (row r (e Nat.one) right
          n.succ) (.cons (row r (e Nat.zero) right n) (.cons (sumRange r.zero r.add (fun l => row r
          (s (n.sub l)) right l.succ) n) (.cons (row r (e Nat.one) j n.succ.succ) (.cons (e Nat.zero
          (j.sub (Int.ofNat n))) (.cons (sumRange r.zero r.add inner n.succ) (.cons (sumRange r.zero
          r.add (fun l => row r (s (n.succ.sub l)) j l.succ) n.succ) (.cons (row r (e Nat.zero) j
          n.succ) (Variables.nil r)))))))))))))) (.add e0 (.add (.add e1 (.add (.sub e2 e3) e4))
          (.add (.add (.sub e5 e6) e7)
          (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
          (.add (.add e6 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) (.add e3
          (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero)))))))))))))))))))
          (.add (.add (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero))))))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))) (.add e0 (.add e1 (.add (.add e5 e2)
          (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero)))))))))))))
          (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
          (.add e7 (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) e4)))))))) rfl))) n

/-- Twice the velocity of the initial data at `i`: twice the value at time one minus the two
neighbours at time zero. -/
def doubledVelocity (r : CommRingOps A relation) (e : Nat → Int → A) (i : Int) : A :=
  (r.sub (r.add (e Nat.one i) (e Nat.one i)) (r.add (e Nat.zero (i.add Int.one)) (e Nat.zero (i.sub
      Int.one))))

/-- **D'Alembert's formula on the grid.** Twice the value at time `n + 1` and place `j` is the sum
of the initial values at the two outer places `j + n + 1` and `j - n - 1`, plus the row of the
doubled initial velocities, plus twice the sources in the backward cone. -/
theorem dAlembert_formula (n : Nat) (h : ∀ m, Nat.lt m n → ∀ i, WaveStep r e s m i) (j : Int) :
    let sources := sumRange r.zero r.add (fun l => row r (s (n.sub l)) j l.succ) n
    r.eqv (r.add (e n.succ j) (e n.succ j))
      (r.add (r.add (r.add (e Nat.zero (j.add (Int.ofNat n.succ))) (e Nat.zero (j.sub (Int.ofNat
          n.succ)))) (row r (doubledVelocity r e) j n.succ)) (r.add sources sources)) :=
  let sources := sumRange r.zero r.add (fun l => row r (s (n.sub l)) j l.succ) n
  let R0 := row r (e Nat.zero) j n
  let R1 := row r (e Nat.one) j n.succ
  let right := row r (fun i => e Nat.zero (i.add Int.one)) j n.succ
  let left := row r (fun i => e Nat.zero (i.sub Int.one)) j n.succ
  have cone := cone_formula law n h j
  have velocity : r.eqv (row r (doubledVelocity r e) j n.succ)
      (r.sub (r.add R1 R1) (r.add right left)) :=
    law.trans (row_sub law (fun i => r.add (e Nat.one i) (e Nat.one i))
        (fun i => r.add (e Nat.zero (i.add Int.one)) (e Nat.zero (i.sub Int.one))) j n.succ)
      (law.sub_congr (row_add law (e Nat.one) (e Nat.one) j n.succ)
        (row_add law (fun i => e Nat.zero (i.add Int.one)) (fun i => e Nat.zero (i.sub Int.one))
          j n.succ))
  (eqv_of_sum law (law.add_congr cone (law.add_congr cone (law.add_congr (law.symm velocity)
      (law.add_congr (row_next law (e Nat.zero) j n) (row_prev law (e Nat.zero) j n))))) (prove r
      law (.cons (e n.succ j) (.cons R1 (.cons R0 (.cons sources (.cons (row r (doubledVelocity r e)
      j n.succ) (.cons (e Nat.zero (j.add (Int.ofNat n.succ))) (.cons (e Nat.zero (j.sub (Int.ofNat
      n.succ))) (.cons right (.cons left (Variables.nil r)))))))))) (.add (.add e0 e0)
      (.add (.add (.sub e1 e2) e3) (.add (.add (.sub e1 e2) e3) (.add e4 (.add (.add e5 e2) (.add e2
      e6)))))) (.add (.add (.add (.add e5 e6) e4) (.add e3 e3)) (.add e0 (.add e0
      (.add (.sub (.add e1 e1) (.add e7
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) (.add e7
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))) rfl))

end Ring

/-! ### The solution with given data -/

/-- The levels `n` and `n + 1` of the scheme with initial levels `a` and `b` and source `s`. -/
def waveLevels (r : CommRingOps A relation) (a b : Int → A) (s : Nat → Int → A) (n : Nat) :
    Prod (Int → A) (Int → A) :=
  Nat.rec (motive := fun _ => Prod (Int → A) (Int → A)) ⟨a, b⟩
    (fun n p => ⟨p.snd, fun j =>
      (r.add (r.sub (r.add (p.snd (j.add Int.one)) (p.snd (j.sub Int.one))) (p.fst j)) (s n.succ
          j))⟩) n

/-- The solution of the scheme with the values `a` at time zero, `b` at time one and source
`s`. -/
def waveSolution (r : CommRingOps A relation) (a b : Int → A) (s : Nat → Int → A) (n : Nat)
    (j : Int) : A := (waveLevels r a b s n).fst j

/-- The computed solution satisfies the equation of the scheme at every centre. -/
theorem waveSolution_step {r : CommRingOps A relation} (law : r.Laws) (a b : Int → A)
    (s : Nat → Int → A) (n : Nat) (j : Int) : WaveStep r (waveSolution r a b s) s n j :=
  law.refl _

end Omega.GridScheme
