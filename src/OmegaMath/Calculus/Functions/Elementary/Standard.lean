/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Elementary.Expression
public import OmegaMath.Calculus.Functions.Elementary.RootDerivative
public import OmegaMath.Calculus.Functions.Exponential.Basic

/-!
Omega original.

The library with the reciprocal, the square root, the exponential function, the sine and the cosine.
The reciprocal is defined on intervals whose endpoints have the same sign, the square root on
intervals of positive numbers, the other three functions everywhere. The derivatives are
`-(1 / x)²`, `√x / (2 x)`, `exp x`, `cos x` and `-sin x`.
-/

noncomputable section

@[expose] public section

namespace Omega.Elementary

open FiniteRatio (Le Lt Equivalent zero one twoPow ceilLog2)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Ordered Overlap AvoidsZero point inside_trans inside_refl widen)
open RatioInterval (magnitude)
open Integral (StreamExtension Extension gap)

/-! ### Computed tests -/

/-- The strict comparison of two ratios as a truth value. -/
def blt (x y : FiniteRatio) : Bool := Bool.not (FiniteRatio.ble y x)

/-- The strict comparison is `true` exactly when the first ratio is less than the second. -/
theorem blt_iff {x y : FiniteRatio} : Iff (Eq (blt x y) Bool.true) (Lt x y) :=
  have flip (b : Bool) : Iff (Eq (Bool.not b) Bool.true) (Not (Eq b Bool.true)) :=
    Bool.rec (motive := fun b => Iff (Eq (Bool.not b) Bool.true) (Not (Eq b Bool.true)))
      (Iff.intro (fun _ => Bool.ne_true_of_eq_false rfl) (fun _ => rfl))
      (Iff.intro (fun h => False.elim (Bool.ne_true_of_eq_false rfl h))
        (fun h => False.elim (h rfl))) b
  Iff.intro
    (fun h => FiniteRatio.lt_iff_not_le.mpr (fun l => (flip _).mp h (FiniteRatio.ble_iff.mpr l)))
    (fun h => (flip _).mpr (fun l => FiniteRatio.lt_iff_not_le.mp h (FiniteRatio.ble_iff.mp l)))

/-- The test for intervals with positive endpoints. -/
def isPositive (E : RatioInterval) : Bool := Bool.and (blt zero E.lower) (blt zero E.upper)

/-- The test for intervals with negative endpoints. -/
def isNegative (E : RatioInterval) : Bool := Bool.and (blt E.lower zero) (blt E.upper zero)

/-- The first test is `true` exactly when both endpoints are positive. -/
theorem isPositive_iff {E : RatioInterval} :
    Iff (Eq (isPositive E) Bool.true) (And (Lt zero E.lower) (Lt zero E.upper)) :=
  Iff.intro
    (fun h => And.intro (blt_iff.mp (Bool.and_parts h).left)
      (blt_iff.mp (Bool.and_parts h).right))
    (fun h => Bool.and_join (blt_iff.mpr h.left) (blt_iff.mpr h.right))

/-- The second test is `true` exactly when both endpoints are negative. -/
theorem isNegative_iff {E : RatioInterval} :
    Iff (Eq (isNegative E) Bool.true) (And (Lt E.lower zero) (Lt E.upper zero)) :=
  Iff.intro
    (fun h => And.intro (blt_iff.mp (Bool.and_parts h).left)
      (blt_iff.mp (Bool.and_parts h).right))
    (fun h => Bool.and_join (blt_iff.mpr h.left) (blt_iff.mpr h.right))

/-- One of the two tests is `true` exactly when the interval avoids zero. -/
theorem avoidsZero_iff {E : RatioInterval} :
    Iff (Eq (Bool.or (isPositive E) (isNegative E)) Bool.true) (AvoidsZero E) :=
  have either (a b : Bool) : Iff (Eq (Bool.or a b) Bool.true)
      (Or (Eq a Bool.true) (Eq b Bool.true)) :=
    Bool.rec (motive := fun a => Iff (Eq (Bool.or a b) Bool.true)
        (Or (Eq a Bool.true) (Eq b Bool.true)))
      (Iff.intro Or.inr (fun h => h.elim
        (fun h => False.elim (Bool.ne_true_of_eq_false rfl h)) (fun h => h)))
      (Iff.intro (fun _ => Or.inl rfl) (fun _ => rfl)) a
  Iff.intro
    (fun h => ((either _ _).mp h).elim (fun p => Or.inl (isPositive_iff.mp p))
      (fun n => Or.inr (isNegative_iff.mp n)))
    (fun h => (either _ _).mpr (h.elim (fun p => Or.inl (isPositive_iff.mpr p))
      (fun n => Or.inr (isNegative_iff.mpr n))))

private theorem sub_half_pos {x : FiniteRatio} (h : Lt zero x) : Lt zero (x.sub x.half) :=
  FiniteRatio.lt_congr (equivalent_refl _) (equivalent_symm (equivalent_trans
    (FiniteRatio.add_congr (equivalent_symm (FiniteRatio.half_add_half x)) (equivalent_refl _))
    (Omega.Polynomial.prove rationalRing rationalRingLaws
      (.cons x.half (Omega.Polynomial.Variables.nil rationalRing))
      (.sub (.add Omega.Polynomial.e0 Omega.Polynomial.e0) Omega.Polynomial.e0)
      Omega.Polynomial.e0 rfl))) (FiniteRatio.half_pos h)

/-- An interval with positive endpoints keeps positive endpoints when it is widened by half of its
lower endpoint. -/
theorem isPositive_widen {E : RatioInterval} (h : Eq (isPositive E) Bool.true) :
    And (Lt zero E.lower.half) (Eq (isPositive (widen E E.lower.half)) Bool.true) :=
  have p := isPositive_iff.mp h
  And.intro (FiniteRatio.half_pos p.left) (isPositive_iff.mpr (And.intro (sub_half_pos p.left)
    (FiniteRatio.lt_congr (rationalRingLaws.add_zero zero) (equivalent_refl _)
      (FiniteRatio.add_lt_add_of_lt_of_le p.right (FiniteRatio.half_pos p.left).left))))

/-- An interval with negative endpoints keeps negative endpoints when it is widened by half of the
distance of its upper endpoint from zero. -/
theorem isNegative_widen {E : RatioInterval} (h : Eq (isNegative E) Bool.true) :
    And (Lt zero E.upper.neg.half) (Eq (isNegative (widen E E.upper.neg.half)) Bool.true) :=
  have p := isNegative_iff.mp h
  have u := FiniteRatio.neg_pos_of_neg p.right
  have hu := FiniteRatio.half_pos u
  And.intro hu (isNegative_iff.mpr (And.intro
    (FiniteRatio.lt_of_le_of_lt (FiniteRatio.sub_le_iff_le_add.mpr (FiniteRatio.le_congr
      (rationalRingLaws.add_zero _) (rationalRingLaws.add_comm _ _)
      (FiniteRatio.add_le_add_left hu.left E.lower))) p.left)
    (FiniteRatio.neg_of_neg_pos (FiniteRatio.lt_congr (equivalent_refl _)
      (Omega.Polynomial.prove rationalRing rationalRingLaws
        (.cons E.upper (.cons E.upper.neg.half (Omega.Polynomial.Variables.nil rationalRing)))
        (.sub (.neg Omega.Polynomial.e0) Omega.Polynomial.e1)
        (.neg (.add Omega.Polynomial.e0 Omega.Polynomial.e1)) rfl) (sub_half_pos u)))))

/-! ### Rates -/

/-- If for every number `j` there are a positive width and a level with a property that is kept by
smaller widths and greater levels, then one width and one level serve all `j` up to `M`. -/
theorem common_rate (P : Nat → FiniteRatio → Nat → Prop)
    (mono : ∀ (j : Nat) {δ δ' : FiniteRatio} {N N' : Nat}, Le δ' δ → Nat.le N N' → P j δ N →
      P j δ' N')
    (h : ∀ j, Exists (fun δ => And (Lt zero δ) (Exists (fun N => P j δ N)))) (M : Nat) :
    Exists (fun δ => And (Lt zero δ) (Exists (fun N => ∀ j, Nat.le j M → P j δ N))) :=
  Nat.rec (motive := fun M =>
      Exists (fun δ => And (Lt zero δ) (Exists (fun N => ∀ j, Nat.le j M → P j δ N))))
    ((h Nat.zero).elim (fun δ hδ => hδ.right.elim (fun N hN => Exists.intro δ
      (And.intro hδ.left (Exists.intro N (fun _ l =>
        Eq.subst (motive := fun j => P j δ N) (Nat.eq_zero_of_le_zero l).symm hN))))))
    (fun M ih => ih.elim (fun δ hδ => hδ.right.elim (fun N hN =>
      (h M.succ).elim (fun δ' hδ' => hδ'.right.elim (fun N' hN' =>
        Exists.intro (FiniteRatio.min δ δ') (And.intro
          (FiniteRatio.min_elim (Lt zero) hδ.left hδ'.left)
          (Exists.intro (Nat.max N N') (fun j l => (Nat.eq_or_lt_of_le l).elim
            (fun e => Eq.subst (motive := fun j => P j _ _) e.symm
              (mono M.succ (FiniteRatio.min_le_right δ δ') (Nat.le_max_right N N') hN'))
            (fun s => mono j (FiniteRatio.min_le_left δ δ') (Nat.le_max_left N N')
              (hN j (Nat.le_of_lt_succ s)))))))))))  M

/-- One rate serves the function `Σ s k x ^ k / k!`, for `|s k| ≤ 1`, on all rational intervals
inside a fixed one. -/
theorem rate_dividedExtension {s : Nat → FiniteRatio} (h : PowerSeries.Bounded s)
    (J : RatioInterval) {ε : FiniteRatio} (hε : Lt zero ε) :
    Exists (fun δ => And (Lt zero δ) (Exists (fun N => ∀ E, Inside E J → ∀ I n, Ordered I →
      Inside I E → Le I.width δ → Nat.le N n →
        Le (((PowerSeries.dividedExtension h E).map n).toFun I).width ε))) :=
  let T (j : Nat) := PowerSeries.dividedTail h (Nat.two_pow_pos j)
  (common_rate (fun j δ N => ∀ I n, Ordered I → Le (magnitude I) (twoPow j) → Le I.width δ →
      Nat.le N n → Le (PowerSeries.enclosure (PowerSeries.divided s) (T j).error I n).width ε)
    (fun _ _ _ _ _ l g p I n o m w r => p I n o m (FiniteRatio.le_trans w l) (Nat.le_trans g r))
    (fun j => Exists.intro ((T j).precision ε) (And.intro
      (Extension.share_pos (PowerSeries.slope_nonneg _
        (FiniteRatio.le_of_lt (FiniteRatio.twoPow_pos j)) (T j).bounds.nonneg _)
        (FiniteRatio.half_pos hε))
      (Exists.intro ((T j).order ε) (fun _ _ o m w r => (T j).width_le hε o m w r))))
    (ceilLog2 (magnitude J))).elim (fun δ hδ => hδ.right.elim (fun N hN =>
      Exists.intro δ (And.intro hδ.left (Exists.intro N (fun E i I n o iE w l =>
        have oE : Ordered E := StreamExtension.domain_ordered o iE
        have small : Nat.le (ceilLog2 (magnitude E)) (ceilLog2 (magnitude J)) :=
          FiniteRatio.ceilLog2_le_iff.mpr (FiniteRatio.le_trans
            (RatioInterval.magnitude_le_of_inside oE i) (FiniteRatio.le_twoPow_ceilLog2 _))
        hN _ small I n o (FiniteRatio.le_trans (RatioInterval.magnitude_le_of_inside o iE)
          (FiniteRatio.le_twoPow_ceilLog2 _)) w l)))))

/-- One rate serves the reciprocal on all intervals inside a fixed one that avoids zero. -/
theorem rate_reciprocal {J : RatioInterval} (h : AvoidsZero J) {ε : FiniteRatio}
    (hε : Lt zero ε) :
    Exists (fun δ => And (Lt zero δ) (∀ I, Ordered I → Inside I J → Le I.width δ →
      Le I.inv.width ε)) :=
  have hM : Le zero ((gap J).mul (gap J)).inv := FiniteRatio.le_of_lt (FiniteRatio.inv_pos_iff.mpr
    (FiniteRatio.mul_pos (Integral.gap_pos h) (Integral.gap_pos h)))
  Exists.intro (ε.mul (((gap J).mul (gap J)).inv.add one).inv) (And.intro
    (Extension.share_pos hM hε)
    (fun _ o i w => FiniteRatio.le_trans
      (Integral.width_inv_le_of_far (Integral.gap_pos h) o
        (Integral.gap_le_abs h (And.intro i.left (FiniteRatio.le_trans o i.right)))
        (Integral.gap_le_abs h (And.intro (FiniteRatio.le_trans i.left o) i.right)))
      (Extension.mul_share_le hM hε w)))

/-- One rate serves the square root on all intervals of nonnegative numbers inside a fixed one. -/
theorem rate_sqrt (J : RatioInterval) {ε : FiniteRatio} (hε : Lt zero ε) :
    Exists (fun δ => And (Lt zero δ) (Exists (fun N => ∀ E (h : Le zero E.lower), Inside E J →
      ∀ I n, Ordered I → Inside I E → Le I.width δ → Nat.le N n →
        Le (((SquareRoot.sqrt E h).map n).toFun I).width ε))) :=
  have hh := FiniteRatio.half_pos hε
  let c := ε.half.half.inv
  have hc : Le zero c :=
    FiniteRatio.le_of_lt (FiniteRatio.inv_pos_iff.mpr (FiniteRatio.half_pos hh))
  have mono {x y : FiniteRatio} (l : Le x y) : Nat.le (ceilLog2 x) (ceilLog2 y) :=
    FiniteRatio.ceilLog2_le_iff.mpr (FiniteRatio.le_trans l (FiniteRatio.le_twoPow_ceilLog2 y))
  have power {s t : Nat} (l : Nat.le s t) : Le (twoPow s) (twoPow t) :=
    FiniteRatio.ceilLog2_le_iff.mp (Nat.le_trans
      (FiniteRatio.ceilLog2_le_iff.mpr (FiniteRatio.le_refl _)) l)
  Exists.intro (ε.half.mul ε.half) (And.intro (FiniteRatio.mul_pos hh hh)
    (Exists.intro (ceilLog2 ((twoPow (ceilLog2 J.upper)).mul c)) (fun E h i I n o iE w l =>
      (SquareRoot.sqrt E h).narrow ε I n hε o iE w (Nat.le_trans
        (mono (FiniteRatio.mul_le_mul_of_nonneg_right hc (power (mono i.right)))) l))))

/-! ### The library -/

/-- The symbols of the standard library. -/
inductive StandardSymbol : Type where
  | reciprocal
  | sqrt
  | exp
  | sin
  | cos

namespace StandardSymbol

/-- The test of a function: the reciprocal needs endpoints of the same sign, the square root
positive endpoints, and the other functions nothing. -/
def test (s : StandardSymbol) (E : RatioInterval) : Bool :=
  StandardSymbol.rec (motive := fun _ => Bool) (Bool.or (isPositive E) (isNegative E))
    (isPositive E) Bool.true Bool.true Bool.true s

/-- The function of a symbol on an interval that passes the test. -/
def extension (s : StandardSymbol) (E : RatioInterval) :
    Eq (s.test E) Bool.true → StreamExtension E :=
  StandardSymbol.rec (motive := fun s => Eq (s.test E) Bool.true → StreamExtension E)
    (fun h => StreamExtension.reciprocal E (avoidsZero_iff.mp h))
    (fun h => SquareRoot.sqrt E (FiniteRatio.le_of_lt (isPositive_iff.mp h).left))
    (fun _ => PowerSeries.exp E) (fun _ => PowerSeries.sin E) (fun _ => PowerSeries.cos E) s

/-- The derivatives of the standard functions: `-(1 / x)²`, `√x (1 / x) / 2`, `exp x`, `cos x` and
`-sin x`. -/
def rule (s : StandardSymbol) : Rule StandardSymbol :=
  StandardSymbol.rec (motive := fun _ => Rule StandardSymbol)
    (.neg (.mul (.apply .reciprocal) (.apply .reciprocal)))
    (.mul (.const one.half) (.mul (.apply .sqrt) (.apply .reciprocal)))
    (.apply .exp) (.apply .cos) (.neg (.apply .sin)) s

/-- The functions in the derivative of a standard function pass their tests wherever this function
does. -/
theorem rule_check (s : StandardSymbol) (E : RatioInterval) :
    Eq (s.test E) Bool.true → Eq ((rule s).check test E) Bool.true :=
  StandardSymbol.rec (motive := fun s => Eq (s.test E) Bool.true →
      Eq ((rule s).check test E) Bool.true)
    (fun h => Bool.and_join h h)
    (fun h => Bool.and_join h (avoidsZero_iff.mpr (Or.inl (isPositive_iff.mp h))))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) s

/-- An interval that passes the test of a standard function can be widened a little. -/
theorem test_widen (s : StandardSymbol) {J : RatioInterval} :
    Eq (s.test J) Bool.true →
      Exists (fun ε => And (Lt zero ε) (Eq (s.test (widen J ε)) Bool.true)) :=
  StandardSymbol.rec (motive := fun s => Eq (s.test J) Bool.true →
      Exists (fun ε => And (Lt zero ε) (Eq (s.test (widen J ε)) Bool.true)))
    (fun h => (avoidsZero_iff.mp h).elim
      (fun p =>
        have w := isPositive_widen (isPositive_iff.mpr p)
        Exists.intro _ (And.intro w.left (avoidsZero_iff.mpr (Or.inl (isPositive_iff.mp w.right)))))
      (fun n =>
        have w := isNegative_widen (isNegative_iff.mpr n)
        Exists.intro _ (And.intro w.left
          (avoidsZero_iff.mpr (Or.inr (isNegative_iff.mp w.right))))))
    (fun h => Exists.intro _ (isPositive_widen h))
    (fun _ => Exists.intro one (And.intro FiniteRatio.zero_lt_one rfl))
    (fun _ => Exists.intro one (And.intro FiniteRatio.zero_lt_one rfl))
    (fun _ => Exists.intro one (And.intro FiniteRatio.zero_lt_one rfl)) s

/-- Ordered intervals inside an interval that passes the test of a standard function pass it. -/
theorem test_inside (s : StandardSymbol) {E J : RatioInterval} (o : Ordered E)
    (i : Inside E J) : Eq (s.test J) Bool.true → Eq (s.test E) Bool.true :=
  StandardSymbol.rec (motive := fun s => Eq (s.test J) Bool.true → Eq (s.test E) Bool.true)
    (fun h => avoidsZero_iff.mpr
      (Integral.avoidsZero_of_inside_avoidsZero (avoidsZero_iff.mp h) o i))
    (fun h =>
      have low := FiniteRatio.lt_of_lt_of_le (isPositive_iff.mp h).left i.left
      isPositive_iff.mpr (And.intro low (FiniteRatio.lt_of_lt_of_le low o)))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) s

/-- The values of a standard function at a rational point do not depend on the interval. -/
theorem overlap (s : StandardSymbol) {E E' : RatioInterval} :
    ∀ (h : Eq (s.test E) Bool.true) (h' : Eq (s.test E') Bool.true) (x : FiniteRatio),
      Inside (point x) E → Inside (point x) E' →
      RatioInterval.Sequence.Overlap ((s.extension E h).value x) ((s.extension E' h').value x) :=
  have self (x : FiniteRatio) : Overlap (point x) (point x) :=
    And.intro (FiniteRatio.le_refl x) (FiniteRatio.le_refl x)
  StandardSymbol.rec (motive := fun s => ∀ (h : Eq (s.test E) Bool.true)
      (h' : Eq (s.test E') Bool.true) (x : FiniteRatio), Inside (point x) E → Inside (point x) E' →
      RatioInterval.Sequence.Overlap ((s.extension E h).value x) ((s.extension E' h').value x))
    (fun h h' x i i' n => StreamExtension.overlap_reciprocal (avoidsZero_iff.mp h)
      (avoidsZero_iff.mp h') (RatioInterval.ordered_point x) (RatioInterval.ordered_point x)
      i i' (self x) n n)
    (fun h h' x i i' n => SquareRoot.overlap_sqrt
      (FiniteRatio.le_of_lt (isPositive_iff.mp h).left)
      (FiniteRatio.le_of_lt (isPositive_iff.mp h').left) (RatioInterval.ordered_point x)
      (RatioInterval.ordered_point x) i i' (self x) n n)
    (fun _ _ x _ _ n => PowerSeries.overlap_exp E E' (self x) n)
    (fun _ _ x _ _ n => PowerSeries.overlap_sin E E' (self x) n)
    (fun _ _ x _ _ n => PowerSeries.overlap_cos E E' (self x) n) s

/-- One rate serves a standard function on all intervals inside a fixed one that passes its test. -/
theorem rate (s : StandardSymbol) {J : RatioInterval} :
    Eq (s.test J) Bool.true → ∀ {ε : FiniteRatio}, Lt zero ε →
      Exists (fun δ => And (Lt zero δ) (Exists (fun N => ∀ E (h : Eq (s.test E) Bool.true),
        Inside E J → ∀ I n, Ordered I → Inside I E → Le I.width δ → Nat.le N n →
          Le (((s.extension E h).map n).toFun I).width ε))) :=
  have drop {f : ∀ E : RatioInterval, StreamExtension E} {ε : FiniteRatio}
      (r : Exists (fun δ => And (Lt zero δ) (Exists (fun N => ∀ E, Inside E J → ∀ I n, Ordered I →
        Inside I E → Le I.width δ → Nat.le N n → Le (((f E).map n).toFun I).width ε)))) :
      Exists (fun δ => And (Lt zero δ) (Exists (fun N => ∀ E, Eq Bool.true Bool.true →
        Inside E J → ∀ I n, Ordered I → Inside I E → Le I.width δ → Nat.le N n →
          Le (((f E).map n).toFun I).width ε))) :=
    r.elim (fun δ hδ => hδ.right.elim (fun N hN => Exists.intro δ
      (And.intro hδ.left (Exists.intro N (fun E _ => hN E)))))
  StandardSymbol.rec (motive := fun s => Eq (s.test J) Bool.true → ∀ {ε : FiniteRatio},
      Lt zero ε → Exists (fun δ => And (Lt zero δ) (Exists (fun N =>
        ∀ E (h : Eq (s.test E) Bool.true), Inside E J → ∀ I n, Ordered I → Inside I E →
          Le I.width δ → Nat.le N n → Le (((s.extension E h).map n).toFun I).width ε))))
    (fun h _ hε => (rate_reciprocal (avoidsZero_iff.mp h) hε).elim (fun δ hδ =>
      Exists.intro δ (And.intro hδ.left (Exists.intro Nat.zero
        (fun _ _ i I _ o iE w _ => hδ.right I o (inside_trans iE i) w)))))
    (fun _ _ hε => (rate_sqrt J hε).elim (fun δ hδ => hδ.right.elim (fun N hN =>
      Exists.intro δ (And.intro hδ.left (Exists.intro N (fun E h => hN E
        (FiniteRatio.le_of_lt (isPositive_iff.mp h).left)))))))
    (fun _ _ hε => drop (rate_dividedExtension PowerSeries.bounded_ones J hε))
    (fun _ _ hε => drop (rate_dividedExtension PowerSeries.bounded_sinSigns J hε))
    (fun _ _ hε => drop (rate_dividedExtension PowerSeries.bounded_cosSigns J hε)) s

/-- The rule of a standard function gives its derivative. -/
theorem primitive (s : StandardSymbol) (E : RatioInterval) :
    ∀ h : Eq (s.test E) Bool.true, Ordered E →
      ((rule s).value test extension E).Primitive (s.extension E h).value E :=
  let one_of (t : StandardSymbol) := guarded (t.test E) (t.extension E)
  StandardSymbol.rec (motive := fun s => ∀ h : Eq (s.test E) Bool.true, Ordered E →
      ((rule s).value test extension E).Primitive (s.extension E h).value E)
    (fun h _ => Eq.subst (motive := fun A : StreamExtension E =>
        (A.mul A).neg.Primitive (extension .reciprocal E h).value E)
      (guarded_eq (extension .reciprocal E) h).symm
      (StreamExtension.primitive_reciprocal (avoidsZero_iff.mp h)))
    (fun h o =>
      have p := isPositive_iff.mp h
      have h' : Eq (test .reciprocal E) Bool.true := avoidsZero_iff.mpr (Or.inl p)
      Eq.subst (motive := fun A : StreamExtension E =>
          ((StreamExtension.constant E one.half).mul (A.mul (one_of .reciprocal))).Primitive
            (extension .sqrt E h).value E)
        (guarded_eq (extension .sqrt E) h).symm
        (Eq.subst (motive := fun B : StreamExtension E =>
            ((StreamExtension.constant E one.half).mul ((extension .sqrt E h).mul B)).Primitive
              (extension .sqrt E h).value E)
          (guarded_eq (extension .reciprocal E) h').symm
          (SquareRoot.primitive_slope o p.left)))
    (fun _ _ => PowerSeries.primitive_exp E E) (fun _ _ => PowerSeries.primitive_sin E E)
    (fun _ _ => PowerSeries.primitive_cos E E) s

end StandardSymbol

/-- The library with the reciprocal, the square root, the exponential function, the sine and the
cosine. The test of the square root asks for positive endpoints, because the square root has no
derivative at zero. So `√e` passes its check only where `e` stays above a positive number. The
square root itself is a stream extension on every interval of nonnegative numbers, zero included
(`SquareRoot.sqrt`, `StreamExtension.sqrtOf`). -/
def standard : Library where
  Symbol := StandardSymbol
  test := StandardSymbol.test
  extension := StandardSymbol.extension
  rule := StandardSymbol.rule
  test_inside := StandardSymbol.test_inside
  test_widen := StandardSymbol.test_widen
  overlap := StandardSymbol.overlap
  rate := StandardSymbol.rate
  rule_check := StandardSymbol.rule_check
  primitive := StandardSymbol.primitive

end Omega.Elementary
