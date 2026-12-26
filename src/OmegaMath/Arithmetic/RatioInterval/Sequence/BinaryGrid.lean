/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.PolynomialRoot
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Pell

/-!
Omega original.

Bisection started from `[a/n, (a+1)/n]` stays on fractions with denominator `n * 2^k`, and one sign
decides each new numerator. The polynomial `x² - 2` on `[1, 2]` is worked out for four levels, and
its enclosure overlaps the sequence of fractions of the powers of `1 + √2`.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open Omega.Polynomial (Variables prove e0 e1 e2 e3)
open FiniteRatio (Le Lt Equivalent zero one natDiv polyEval derivative)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le
  natDiv_equivalent_iff)

/-! ### Halving on fractions with a common denominator -/

/-- The chosen half depends only on the values of the endpoints when `f` depends only on the value
of its argument. -/
theorem halve_same {f : FiniteRatio → FiniteRatio}
    (congr : ∀ x y, Equivalent x y → Equivalent (f x) (f y)) {I J : RatioInterval}
    (h : Same I J) : Same (halve f I) (halve f J) :=
  have mid : Equivalent I.midpoint J.midpoint :=
    FiniteRatio.half_congr (FiniteRatio.add_congr h.left h.right)
  have v := congr _ _ mid
  halve_elim (fun T => Same T (halve f J))
    (fun g => Eq.subst (motive := fun T => Same I.lowerHalf T)
      (halve_of_nonneg (FiniteRatio.le_congr (equivalent_refl zero) v g)).symm
      (And.intro h.left mid))
    (fun g => Eq.subst (motive := fun T => Same I.upperHalf T)
      (halve_of_neg (FiniteRatio.lt_congr v (equivalent_refl zero) g)).symm
      (And.intro mid h.right))

/-- The interval `[a/n, (a+1)/n]`. -/
def cell (a n : Nat) : RatioInterval := ⟨natDiv a n, natDiv a.succ n⟩

private theorem pos_double {n : Nat} (hn : Nat.lt Nat.zero n) : Nat.lt Nat.zero (n.add n) :=
  Nat.le_trans hn (Nat.le_add_right n n)

private theorem natDiv_double (a : Nat) {n : Nat} (hn : Nat.lt Nat.zero n) :
    Equivalent (natDiv a n) (natDiv (a.add a) (n.add n)) :=
  (natDiv_equivalent_iff hn (pos_double hn)).mpr
    ((Nat.mul_add a n n).trans (Nat.add_mul a a n).symm)

private theorem natDiv_add_same (a b : Nat) {n : Nat} (hn : Nat.lt Nat.zero n) :
    Equivalent ((natDiv a n).add (natDiv b n)) (natDiv (a.add b) n) :=
  equivalent_trans (FiniteRatio.natDiv_add a b hn hn)
    ((natDiv_equivalent_iff (Arithmetic.mul_pos hn hn) hn).mpr
      ((congrArg (fun t : Nat => t.mul n) (Nat.add_mul a b n).symm).trans
        (Nat.mul_assoc (a.add b) n n)))

private theorem midpoint_cell (a : Nat) {n : Nat} (hn : Nat.lt Nat.zero n) :
    Equivalent (cell a n).midpoint (natDiv (a.add a).succ (n.add n)) :=
  equivalent_trans (FiniteRatio.half_congr (natDiv_add_same a a.succ hn))
    (equivalent_trans (FiniteRatio.natDiv_mul (a.add a).succ Nat.one hn (Nat.zero_lt_succ _))
      (FiniteRatio.le_antisymm
        (FiniteRatio.le_of_eq (Eq.map₂ natDiv (Nat.mul_one _) (Nat.mul_two n)))
        (FiniteRatio.le_of_eq (Eq.map₂ natDiv (Nat.mul_one _) (Nat.mul_two n)).symm)))

/-- One bisection step on `[a/n, (a+1)/n]` gives `[2a/2n, (2a+1)/2n]` when `f` is at least zero at
`(2a+1)/2n`. -/
theorem halve_cell_left {f : FiniteRatio → FiniteRatio}
    (congr : ∀ x y, Equivalent x y → Equivalent (f x) (f y)) {I : RatioInterval} {a n : Nat}
    (hn : Nat.lt Nat.zero n) (h : Same I (cell a n))
    (s : Le zero (f (natDiv (a.add a).succ (n.add n)))) :
    Same (halve f I) (cell (a.add a) (n.add n)) :=
  have mid := midpoint_cell a hn
  have step := halve_of_nonneg (f := f) (I := cell a n)
    (FiniteRatio.le_congr (equivalent_refl zero) (equivalent_symm (congr _ _ mid)) s)
  same_trans (halve_same congr h) (Eq.subst (motive := fun T =>
    Same T (cell (a.add a) (n.add n))) step.symm (And.intro (natDiv_double a hn) mid))

/-- One bisection step on `[a/n, (a+1)/n]` gives `[(2a+1)/2n, (2a+2)/2n]` when `f` is negative at
`(2a+1)/2n`. -/
theorem halve_cell_right {f : FiniteRatio → FiniteRatio}
    (congr : ∀ x y, Equivalent x y → Equivalent (f x) (f y)) {I : RatioInterval} {a n : Nat}
    (hn : Nat.lt Nat.zero n) (h : Same I (cell a n))
    (s : Lt (f (natDiv (a.add a).succ (n.add n))) zero) :
    Same (halve f I) (cell (a.add a).succ (n.add n)) :=
  have mid := midpoint_cell a hn
  have step := halve_of_neg (f := f) (I := cell a n)
    (FiniteRatio.lt_congr (equivalent_symm (congr _ _ mid)) (equivalent_refl zero) s)
  have top : Eq (a.succ.add a.succ) (a.add a).succ.succ :=
    congrArg Nat.succ (Nat.succ_add a a)
  same_trans (halve_same congr h) (Eq.subst (motive := fun T =>
    Same T (cell (a.add a).succ (n.add n))) step.symm (And.intro mid
      (Eq.subst (motive := fun t => Equivalent (natDiv a.succ n) (natDiv t (n.add n))) top
        (natDiv_double a.succ hn))))

/-! ### The sign of a quadratic at a fraction -/

/-- The coefficients of `x² - t x + (c - e)` for natural numbers `c`, `e` and `t`. -/
def signedQuadratic (c e t : Nat) : List FiniteRatio :=
  List.cons ((natDiv c Nat.one).sub (natDiv e Nat.one))
    (List.cons (natDiv t Nat.one).neg (List.cons one List.nil))

private theorem scale_whole (c : Nat) {d : Nat} (hd : Nat.lt Nat.zero d) :
    Equivalent (natDiv c Nat.one) (natDiv (c.mul d) d) :=
  (natDiv_equivalent_iff Nat.zero_lt_one hd).mpr (Nat.mul_one (c.mul d)).symm

/-- The value of `x² - t x + (c - e)` at `m/n` is `((m² + c n²) - (t m n + e n²)) / n²`. -/
theorem polyEval_signedQuadratic (c e t m : Nat) {n : Nat} (hn : Nat.lt Nat.zero n) :
    Equivalent (polyEval (signedQuadratic c e t) (natDiv m n))
      ((natDiv ((m.mul m).add (c.mul (n.mul n))) (n.mul n)).sub
        (natDiv ((t.mul (m.mul n)).add (e.mul (n.mul n))) (n.mul n))) :=
  let x := natDiv m n
  let d := n.mul n
  have hd : Nat.lt Nat.zero d := Arithmetic.mul_pos hn hn
  have square : Equivalent (x.mul x) (natDiv (m.mul m) d) := FiniteRatio.natDiv_mul m m hn hn
  have linear : Equivalent ((natDiv t Nat.one).mul x) (natDiv (t.mul (m.mul n)) d) :=
    equivalent_trans (FiniteRatio.natDiv_mul t m Nat.zero_lt_one hn)
      ((natDiv_equivalent_iff (Arithmetic.mul_pos Nat.zero_lt_one hn) hd).mpr
        ((Nat.mul_assoc t m d).trans ((congrArg t.mul (Nat.mul_assoc m n n).symm).trans
          ((Nat.mul_assoc t (m.mul n) n).symm.trans
            (congrArg (t.mul (m.mul n)).mul (Nat.one_mul n).symm)))))
  have plus := equivalent_trans (FiniteRatio.add_congr square (scale_whole c hd))
    (natDiv_add_same (m.mul m) (c.mul d) hd)
  have minus := equivalent_trans (FiniteRatio.add_congr linear (scale_whole e hd))
    (natDiv_add_same (t.mul (m.mul n)) (e.mul d) hd)
  equivalent_trans
    (prove rationalRing rationalRingLaws
      (.cons (natDiv c Nat.one) (.cons (natDiv e Nat.one) (.cons (natDiv t Nat.one) (.cons x
        (Variables.nil rationalRing)))))
      (.add (.sub e0 e1) (.mul e3 (.add (.neg e2) (.mul e3 (.add .one (.mul e3 .zero))))))
      (.sub (.add (.mul e3 e3) e0) (.add (.mul e2 e3) e1)) rfl)
    (FiniteRatio.add_congr plus (FiniteRatio.neg_congr minus))

private theorem natDiv_le_same {a b d : Nat} (hd : Nat.lt Nat.zero d) (h : Nat.le a b) :
    Le (natDiv a d) (natDiv b d) :=
  (FiniteRatio.natDiv_le_iff hd hd).mpr (Nat.mul_le_mul_right d h)

/-- `x² - t x + (c - e)` is at least zero at `m/n` when `t m n + e n² ≤ m² + c n²`. -/
theorem signedQuadratic_nonneg {c e t m n : Nat} (hn : Nat.lt Nat.zero n)
    (h : Nat.le ((t.mul (m.mul n)).add (e.mul (n.mul n))) ((m.mul m).add (c.mul (n.mul n)))) :
    Le zero (polyEval (signedQuadratic c e t) (natDiv m n)) :=
  FiniteRatio.le_congr (equivalent_refl zero)
    (equivalent_symm (polyEval_signedQuadratic c e t m hn))
    (FiniteRatio.sub_nonneg_iff.mpr (natDiv_le_same (Arithmetic.mul_pos hn hn) h))

/-- `x² - t x + (c - e)` is negative at `m/n` when `m² + c n² < t m n + e n²`. -/
theorem signedQuadratic_neg {c e t m n : Nat} (hn : Nat.lt Nat.zero n)
    (h : Nat.lt ((m.mul m).add (c.mul (n.mul n))) ((t.mul (m.mul n)).add (e.mul (n.mul n)))) :
    Lt (polyEval (signedQuadratic c e t) (natDiv m n)) zero :=
  have hd := Arithmetic.mul_pos hn hn
  FiniteRatio.neg_of_neg_pos (FiniteRatio.lt_congr (equivalent_refl zero)
    (equivalent_trans (equivalent_symm (FiniteRatio.neg_sub _ _))
      (FiniteRatio.neg_congr (equivalent_symm (polyEval_signedQuadratic c e t m hn))))
    (FiniteRatio.sub_pos_iff.mpr ((FiniteRatio.natDiv_lt_iff hd hd).mpr
      (Nat.le_trans (Nat.add_le_add_left hd (((m.mul m).add (c.mul (n.mul n))).mul (n.mul n)))
        (Eq.subst (motive := fun z => Nat.le z _) (Nat.succ_mul _ _)
          (Nat.mul_le_mul_right (n.mul n) h))))))

/-- `x² - t x + (c - e)` is positive at `m/n` when `t m n + e n² < m² + c n²`. -/
theorem signedQuadratic_pos {c e t m n : Nat} (hn : Nat.lt Nat.zero n)
    (h : Nat.lt ((t.mul (m.mul n)).add (e.mul (n.mul n))) ((m.mul m).add (c.mul (n.mul n)))) :
    Lt zero (polyEval (signedQuadratic c e t) (natDiv m n)) :=
  have hd := Arithmetic.mul_pos hn hn
  FiniteRatio.lt_congr (equivalent_refl zero)
    (equivalent_symm (polyEval_signedQuadratic c e t m hn))
    (FiniteRatio.sub_pos_iff.mpr ((FiniteRatio.natDiv_lt_iff hd hd).mpr
      (Nat.le_trans (Nat.add_le_add_left hd (((t.mul (m.mul n)).add (e.mul (n.mul n))).mul
          (n.mul n)))
        (Eq.subst (motive := fun z => Nat.le z _) (Nat.succ_mul _ _)
          (Nat.mul_le_mul_right (n.mul n) h)))))

/-! ### The polynomial `x² - 2` -/

namespace SquareRootTwo

private abbrev two : Nat := Nat.one.succ
private abbrev three : Nat := two.succ
private abbrev four : Nat := three.succ
private abbrev eight : Nat := four.add four

/-- The coefficients of `x² - 2`. -/
def polynomial : List FiniteRatio := signedQuadratic Nat.zero Nat.one.succ Nat.zero

/-- The bisection of `x² - 2` on `[1, 2]`. -/
def enclosure : Nat → RatioInterval := Sequence.bisect (polyEval polynomial) (cell Nat.one Nat.one)

/-- The value of `x² - 2` at `x`. -/
theorem polyEval_polynomial (x : FiniteRatio) :
    Equivalent (polyEval polynomial x) ((x.mul x).sub (natDiv Nat.one.succ Nat.one)) :=
  prove rationalRing rationalRingLaws
    (.cons (natDiv two Nat.one) (.cons x (Variables.nil rationalRing)))
    (.add (.sub .zero e0) (.mul e1 (.add (.neg .zero) (.mul e1 (.add .one (.mul e1 .zero))))))
    (.sub (.mul e1 e1) e0) rfl

private theorem le_two_self : Nat.le Nat.one two := Nat.le_succ Nat.one

private theorem start : Rises (polyEval polynomial) (cell Nat.one Nat.one) :=
  And.intro
    (signedQuadratic_neg (c := Nat.zero) (e := two) (t := Nat.zero) (m := Nat.one)
      Nat.zero_lt_one (Nat.le_refl two)).left
    (signedQuadratic_nonneg (c := Nat.zero) (e := two) (t := Nat.zero) (m := two)
      Nat.zero_lt_one (Nat.le_add_right two two))

private theorem start_ordered : Ordered (cell Nat.one Nat.one) :=
  (FiniteRatio.natDiv_le_iff Nat.zero_lt_one Nat.zero_lt_one).mpr le_two_self

/-- The intervals are ordered, nested and at most `2^-k` wide at level `k`. -/
theorem isDyadic_enclosure : Sequence.IsDyadic enclosure :=
  Sequence.isDyadic_bisect (s := Nat.zero) (polyEval polynomial) start_ordered
    (FiniteRatio.le_of_equivalent rfl)

/-- `x² - 2` is at most zero at every lower endpoint and at least zero at every upper one. -/
theorem rises_enclosure (k : Nat) : Rises (polyEval polynomial) (enclosure k) :=
  Sequence.rises_bisect start k

private theorem congr (x y : FiniteRatio) (h : Equivalent x y) :
    Equivalent (polyEval polynomial x) (polyEval polynomial y) :=
  FiniteRatio.polyEval_congr polynomial h

private abbrev five : Nat := four.succ
private abbrev eleven : Nat := (five.add five).succ

private theorem level_one : Same (enclosure Nat.one) (cell two two) :=
  halve_cell_left congr (n := Nat.one) (a := Nat.one) (Nat.zero_lt_succ _) (same_refl _)
    (signedQuadratic_nonneg (m := three) (Nat.zero_lt_succ _) (Nat.le.intro (k := Nat.one) rfl))

private theorem level_two : Same (enclosure two) (cell five four) :=
  halve_cell_right congr (n := two) (a := two) (Nat.zero_lt_succ _) level_one
    (signedQuadratic_neg (m := five) (Nat.zero_lt_succ _) (Nat.le.intro (k := four.add two) rfl))

private theorem level_three : Same (enclosure three) (cell eleven eight) :=
  halve_cell_right congr (n := four) (a := five) (Nat.zero_lt_succ _) level_two
    (signedQuadratic_neg (m := eleven) (Nat.zero_lt_succ _)
      (Nat.le.intro (k := four.add two) rfl))

private theorem level_four : Same (enclosure four) (cell (eleven.add eleven) (eight.add eight)) :=
  halve_cell_left congr (n := eight) (a := eleven) (Nat.zero_lt_succ _) level_three
    (signedQuadratic_nonneg (m := (eleven.add eleven).succ) (Nat.zero_lt_succ _)
      (Nat.le.intro (k := (eight.add eight).add Nat.one) rfl))

/-- The first four halvings give `[1, 3/2]`, `[5/4, 3/2]`, `[11/8, 3/2]` and `[11/8, 23/16]`. -/
theorem first_levels :
    let two : Nat := Nat.one.succ
    let three : Nat := two.succ
    let four : Nat := three.succ
    let eight : Nat := four.add four
    And (And (Same (enclosure Nat.one) ⟨natDiv Nat.one Nat.one, natDiv three two⟩)
        (Same (enclosure two) ⟨natDiv four.succ four, natDiv three two⟩))
      (And (Same (enclosure three) ⟨natDiv (eight.add three) eight, natDiv three two⟩)
        (Same (enclosure four) ⟨natDiv (eight.add three) eight,
          natDiv ((eight.add eight).add (four.add three)) (eight.add eight)⟩)) :=
  And.intro
    (And.intro (same_trans level_one (And.intro rfl rfl))
      (same_trans level_two (And.intro rfl rfl)))
    (And.intro (same_trans level_three (And.intro rfl rfl))
      (same_trans level_four (And.intro rfl rfl)))

/-- The derivative of `x² - 2` has the interval value `[2, 4]` on `[1, 2]`. -/
theorem derivative_avoidsZero :
    AvoidsZero (polyValue (derivative polynomial) (cell Nat.one Nat.one)) :=
  Or.inl (And.intro (FiniteRatio.natDiv_pos (m := two) (Nat.zero_lt_succ _) Nat.one)
    (FiniteRatio.natDiv_pos (m := four) (Nat.zero_lt_succ _) Nat.one))

/-- Every interval between consecutive fractions of the powers of `1 + √2` lies inside
`[1, 2]`, and `x² - 2` rises across it. -/
theorem rises_pell (k : Nat) :
    And (Inside (Pell.pell k) (cell Nat.one Nat.one)) (Rises (polyEval polynomial) (Pell.pell k)) :=
  let I := Pell.pell k
  have o : Ordered I := Pell.isDyadic_pell.ordered k
  have first : Inside (Pell.pell Nat.zero) (cell Nat.one Nat.one) := And.intro
    (FiniteRatio.le_refl _) ((FiniteRatio.natDiv_le_iff (m := three) (n := two) (m' := two)
      (Nat.zero_lt_succ _) Nat.zero_lt_one).mpr (Nat.le_succ three))
  have n := Pell.isDyadic_pell.nested Nat.zero k (Nat.zero_le k)
  have i : Inside I (cell Nat.one Nat.one) := And.intro (FiniteRatio.le_trans first.left n.left)
    (FiniteRatio.le_trans n.right first.right)
  have nn : Le zero I.lower := FiniteRatio.le_trans (FiniteRatio.natDiv_nonneg _ _) i.left
  have s := overlap_congr (mul_same_of_nonneg nn nn o o) (same_refl _)
    (QuadraticPowers.overlap_square (D := two) (a := Nat.one) (b := Nat.one) (c := Nat.one) rfl
      Nat.zero_lt_one Nat.zero_lt_one k)
  And.intro i (And.intro
    (FiniteRatio.le_congr (equivalent_symm (polyEval_polynomial _)) (equivalent_refl zero)
      (FiniteRatio.sub_le_iff_le_add.mpr (FiniteRatio.le_congr (equivalent_refl _)
        (equivalent_symm (rationalRingLaws.add_zero _)) s.left)))
    (FiniteRatio.le_congr (equivalent_refl zero) (equivalent_symm (polyEval_polynomial _))
      (FiniteRatio.sub_nonneg_iff.mpr s.right)))

/-- The bisection of `x² - 2` on `[1, 2]` and the intervals between consecutive fractions of the
powers of `1 + √2` overlap at every pair of levels. -/
theorem overlap_pell (k m : Nat) : Overlap (enclosure k) (Pell.pell m) :=
  Sequence.enclosures_overlap polynomial derivative_avoidsZero isDyadic_enclosure.ordered
    Pell.isDyadic_pell.ordered (Sequence.bisect_inside _ start_ordered)
    (fun j => (rises_pell j).left) (fun j => Or.inl (rises_enclosure j))
    (fun j => Or.inl (rises_pell j).right) k m

end SquareRootTwo

end Omega.RatioInterval
