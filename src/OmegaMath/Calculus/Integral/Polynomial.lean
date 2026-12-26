/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Antiderivative
public import OmegaMath.Calculus.Integral.Enclosure
public import OmegaMath.Calculus.PolynomialError.Enclosure

/-!
Omega original.

The integral of a polynomial with rational coefficients. Every enclosure of the integral from `a`
to `b` contains `Q(b) - Q(a)` for the termwise antiderivative `Q`; the enclosures are nested, their
width at level `n` is at most `M (b - a)² / 2 ^ n` with `M` computed from the coefficients and the
endpoints, and `Q(b) - Q(a)` is the only rational number in all of them.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence

open FiniteRatio (Le Equivalent one dyadic)
open FiniteRatio (equivalent_refl)

private theorem le_of_mem {I : Nat → RatioInterval} (h : IsDyadic I) {x y : FiniteRatio}
    (hx : ∀ k, Mem x (I k)) (hy : ∀ k, Mem y (I k)) : Le x y :=
  RatioPolynomial.le_of_forall_dyadic (K := one) (fun k =>
    have p := (mem_iff_of_ordered (h.ordered k)).mp (hx k)
    have q := (mem_iff_of_ordered (h.ordered k)).mp (hy k)
    have w : Le ((I k).upper.sub (I k).lower) (one.mul (dyadic k)) :=
      FiniteRatio.le_trans (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (h.rate k))
        (FiniteRatio.ge_of_equivalent (FiniteRatio.one_mul _))
    FiniteRatio.le_trans p.right (FiniteRatio.le_trans (FiniteRatio.sub_le_iff_le_add.mp w)
      (FiniteRatio.add_le_add_right q.left _)))

/-- An ordered sequence of intervals of width at most `2 ^ -k` contains at most one rational number
at all levels. -/
theorem equivalent_of_mem {I : Nat → RatioInterval} (h : IsDyadic I) {x y : FiniteRatio}
    (hx : ∀ k, Mem x (I k)) (hy : ∀ k, Mem y (I k)) : Equivalent x y :=
  FiniteRatio.le_antisymm (le_of_mem h hx hy) (le_of_mem h hy hx)

end Omega.RatioInterval.Sequence

namespace Omega.Integral

open FiniteRatio (Le Lt Equivalent zero one dyadic twoPow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered point magnitude)
open RatioInterval.Sequence (IsDyadic Nested sample shift)
open RatioPolynomial (value derivative absolute horner powerSum antiderivative)

/-! ### Increments of an antiderivative -/

/-- Let `Q` be a polynomial and `F` any map of intervals such that on each of the first `N` pieces
`F(piece)` contains the derivative of `Q` at the rational points of the piece. The interval sum
then contains the increment of `Q` over these pieces. The length may have either sign. -/
theorem increment_mem_pieces (Q : List FiniteRatio) (F : RatioInterval → RatioInterval)
    (a ℓ : FiniteRatio) (N : Nat) (h : ∀ i, Nat.lt i N → ∀ y, Mem y (cell a ℓ i) →
      Mem (derivative Nat.one Q y) (F (cell a ℓ i))) :
    Mem ((value Q (node a ℓ N)).sub (value Q a)) (pieces F a ℓ N) :=
  Nat.rec (motive := fun N => (∀ i, Nat.lt i N → ∀ y, Mem y (cell a ℓ i) →
      Mem (derivative Nat.one Q y) (F (cell a ℓ i))) →
      Mem ((value Q (node a ℓ N)).sub (value Q a)) (pieces F a ℓ N))
    (fun _ => RatioInterval.mem_congr (equivalent_symm (equivalent_trans
      (FiniteRatio.add_congr (RatioPolynomial.value_congr Q (node_zero a ℓ)) (equivalent_refl _))
      (FiniteRatio.sub_self (value Q a)))) (RatioPolynomial.mem_point zero))
    (fun N ih h =>
      let x := node a ℓ N
      have stop : Equivalent (x.add ℓ) (node a ℓ N.succ) :=
        rationalRingLaws.add_assoc a (RatioPolynomial.ratios.nsmul N ℓ) ℓ
      have last : Mem ((value Q (node a ℓ N.succ)).sub (value Q x))
          ((point ℓ).mul (F (cell a ℓ N))) :=
        RatioInterval.mem_congr
          (FiniteRatio.add_congr (RatioPolynomial.value_congr Q stop) (equivalent_refl _))
          (RatioPolynomial.increment_mem Q (x := x) (h := ℓ) (fun y hy =>
            h N (Nat.lt_succ_self N) y
              (RatioInterval.mem_of_same (And.intro (equivalent_refl x) stop) hy)))
      RatioInterval.mem_congr
        (equivalent_trans (rationalRingLaws.add_comm _ _) (FiniteRatio.sub_add_sub_cancel _ _ _))
        (RatioPolynomial.mem_add_of_ordered (ordered_pieces F a ℓ N)
          (RatioInterval.ordered_mul _ _) (ih (fun i l => h i (Nat.le_succ_of_le l))) last)) N h

/-- Let `Q` be a polynomial and `F` any map of intervals whose value at a piece of level `n`
contains the derivative of `Q` at the rational points of the piece. The level-`n` enclosure of the
integral of `F` from `a` to `b` then contains `Q(b) - Q(a)`, also for `b < a`. -/
theorem increment_mem_enclosure (Q : List FiniteRatio) (F : RatioInterval → RatioInterval)
    (a b : FiniteRatio) (n : Nat) (h : ∀ i, Nat.lt i (Nat.one.succ.pow n) → ∀ y,
      Mem y (cell a (pieceLength a b n) i) →
      Mem (derivative Nat.one Q y) (F (cell a (pieceLength a b n) i))) :
    Mem ((value Q b).sub (value Q a)) (enclosure F a b n) :=
  RatioInterval.mem_congr (FiniteRatio.add_congr
      (RatioPolynomial.value_congr Q (node_pieceLength a b n)) (equivalent_refl _))
    (increment_mem_pieces Q F a _ _ h)

/-- Let `p` be a polynomial, `Q` its termwise antiderivative and `F` any map of intervals such that
`F(I)` contains `p(y)` for every rational point `y` of `I`. Every enclosure of the integral of `F`
from `a` to `b` contains `Q(b) - Q(a)`. -/
theorem antiderivative_mem_enclosure (p : List FiniteRatio) {F : RatioInterval → RatioInterval}
    (h : ∀ I y, Mem y I → Mem (value p y) (F I)) (a b : FiniteRatio) (n : Nat) :
    Mem ((value (antiderivative p) b).sub (value (antiderivative p) a)) (enclosure F a b n) :=
  increment_mem_enclosure (antiderivative p) F a b n (fun _ _ y hy => RatioInterval.mem_congr
    (equivalent_symm (RatioPolynomial.derivative_antiderivative p y)) (h _ y hy))

/-- Let `p` be a polynomial, `Q` its termwise antiderivative and `F` a monotone interval map whose
value at `[x, x]` contains `p(x)` for every rational point `x` of `[a, b]`. Every enclosure of the
integral of `F` from `a` to `b` contains `Q(b) - Q(a)`. -/
theorem antiderivative_mem_enclosure_of_points (p : List FiniteRatio) {D : RatioInterval}
    (F : IntervalMap D) {a b : FiniteRatio} (hab : Le a b) (hD : Inside ⟨a, b⟩ D)
    (h : ∀ x, Le a x → Le x b → Mem (value p x) (F.toFun (point x))) (n : Nat) :
    Mem ((value (antiderivative p) b).sub (value (antiderivative p) a))
      (enclosure F.toFun a b n) :=
  increment_mem_enclosure (antiderivative p) F.toFun a b n (fun i l y hy =>
    let I := cell a (pieceLength a b n) i
    have inside : Inside I ⟨a, b⟩ := cell_pieceLength_inside hab n l
    have hI : Inside I D := RatioInterval.inside_trans inside hD
    have here := (RatioInterval.mem_iff_of_ordered
      (ordered_cell (pieceLength_nonneg hab n) i)).mp hy
    have small : Inside (point y) I := here
    have oy : Ordered (point y) := FiniteRatio.le_refl y
    RatioInterval.mem_congr
      (equivalent_symm (RatioPolynomial.derivative_antiderivative p y))
      (RatioInterval.mem_of_inside
        (F.ordered (point y) oy (RatioInterval.inside_trans small hI))
        (F.inside (point y) I oy small hI)
        (h y (FiniteRatio.le_trans inside.left here.left)
          (FiniteRatio.le_trans here.right inside.right))))

/-- Let `F` be an interval extension whose value at `[x, x]` contains `p(x)` for every rational
point `x` of `[a, b]`, where `p` is a polynomial with termwise antiderivative `Q`. A rational
number lies in all intervals of the integral of `F` from `a` to `b` exactly when it is `Q(b) -
Q(a)`. -/
theorem mem_integral_iff (p : List FiniteRatio) {D : RatioInterval} (F : Extension D)
    {a b : FiniteRatio} (hab : Le a b) (hD : Inside ⟨a, b⟩ D)
    (h : ∀ x, Le a x → Le x b → Mem (value p x) (F.map.toFun (point x))) (x : FiniteRatio) :
    Iff (∀ k, Mem x (integral F a b k))
      (Equivalent x ((value (antiderivative p) b).sub (value (antiderivative p) a))) :=
  have all := fun k => antiderivative_mem_enclosure_of_points p F.map hab hD h
    (RatioInterval.Sequence.sampleLevel (level F a b) k)
  Iff.intro (fun hx => RatioInterval.Sequence.equivalent_of_mem (isDyadic_integral F hab hD) hx all)
    (fun e k => RatioInterval.mem_congr (equivalent_symm e) (all k))

/-! ### The interval extension of a polynomial -/

/-- Horner's interval value of `p` as a monotone interval map, on every interval `D`. -/
def polynomialMap (p : List FiniteRatio) (D : RatioInterval) : IntervalMap D where
  toFun := horner p
  ordered I _ _ := RatioPolynomial.ordered_horner p I
  inside _ _ o h _ := RatioPolynomial.horner_inside p o h

/-- The factor `M` of `p` on `D`: the first derivative, at the largest absolute value of a point of
`D`, of the polynomial with the absolute values of the coefficients of `p`. -/
def factor (p : List FiniteRatio) (D : RatioInterval) : FiniteRatio :=
  derivative Nat.one (absolute p) (magnitude D)

/-- The factor of a polynomial is nonnegative. -/
theorem factor_nonneg (p : List FiniteRatio) (D : RatioInterval) : Le zero (factor p D) :=
  FiniteRatio.le_trans (FiniteRatio.abs_nonneg _)
    (RatioPolynomial.abs_derivative_le Nat.one p (x := D.lower) (FiniteRatio.le_max_left _ _))

/-- On ordered intervals inside `D` Horner's value of `p` is at most `M` times as wide as the input,
where `M` is the factor of `p` on `D`. -/
theorem width_horner_le_factor (p : List FiniteRatio) (D : RatioInterval) (I : RatioInterval)
    (o : Ordered I) (h : Inside I D) :
    Le (horner p I).width ((factor p D).mul I.width) :=
  FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
    (FiniteRatio.le_trans
      (RatioPolynomial.abs_width_horner_le p (RatioInterval.magnitude_le_of_inside o h))
      (FiniteRatio.le_of_equivalent (equivalent_trans (FiniteRatio.mul_comm _ _)
        (FiniteRatio.mul_congr (equivalent_refl _)
          (FiniteRatio.abs_of_nonneg (FiniteRatio.sub_nonneg_iff.mpr o))))))

/-- The polynomial `p` as an interval extension on `D`, by Horner's rule. -/
def polynomialExtension (p : List FiniteRatio) (D : RatioInterval) : Extension D :=
  Extension.ofFactor (polynomialMap p D) (factor p D) (factor_nonneg p D)
    (width_horner_le_factor p D)

/-- The integral of the polynomial `p` from `a` to `b`: Horner's enclosures, read `s` levels later
with `2 ^ s ≥ M (b - a)²` computed from the coefficients and the endpoints. -/
def polynomialIntegral (p : List FiniteRatio) (a b : FiniteRatio) : Nat → RatioInterval :=
  sample (shift (factorShift (factor p ⟨a, b⟩) a b)) (enclosure (horner p) a b)

/-- The enclosures of the integral of a polynomial are nested: level `n + 1`, and every later level,
lies inside level `n`. -/
theorem nested_enclosure_horner (p : List FiniteRatio) {a b : FiniteRatio} (h : Le a b) :
    Nested (enclosure (horner p) a b) :=
  nested_enclosure (polynomialMap p ⟨a, b⟩) h (RatioInterval.inside_refl _)

/-- The level-`n` enclosure of the integral of a polynomial `p` from `a` to `b` has width at most
`M (b - a)² / 2 ^ n`, where `M` is the first derivative, at `max |a| |b|`, of the polynomial with
the absolute values of the coefficients of `p`. -/
theorem abs_width_enclosure_horner_le (p : List FiniteRatio) {a b : FiniteRatio} (h : Le a b)
    (n : Nat) : Le (enclosure (horner p) a b n).width.abs
      (((derivative Nat.one (absolute p) (FiniteRatio.max a.abs b.abs)).mul
        ((b.sub a).mul (b.sub a))).mul (dyadic n)) :=
  abs_width_enclosure_le_factor (polynomialMap p ⟨a, b⟩) h (RatioInterval.inside_refl _)
    (width_horner_le_factor p ⟨a, b⟩) n

/-- Every enclosure of the integral of a polynomial `p` from `a` to `b` contains `Q(b) - Q(a)` for
the termwise antiderivative `Q` of `p`. -/
theorem antiderivative_mem_enclosure_horner (p : List FiniteRatio) (a b : FiniteRatio) (n : Nat) :
    Mem ((value (antiderivative p) b).sub (value (antiderivative p) a))
      (enclosure (horner p) a b n) :=
  antiderivative_mem_enclosure p (fun _ _ => RatioPolynomial.value_mem_horner p) a b n

/-- The integral of a rational polynomial `p` from `a` to `b` is an ordered nested sequence of
rational intervals of width at most `2 ^ -k`. -/
theorem isDyadic_polynomialIntegral (p : List FiniteRatio) {a b : FiniteRatio} (h : Le a b) :
    IsDyadic (polynomialIntegral p a b) :=
  isDyadic_enclosure_of_factor (polynomialMap p ⟨a, b⟩) h (RatioInterval.inside_refl _)
    (width_horner_le_factor p ⟨a, b⟩) (le_twoPow_factorShift _ a b)

/-- A rational number lies in all intervals of the integral of `p` from `a` to `b` exactly when it
is `Q(b) - Q(a)` for the termwise antiderivative `Q` of `p`. -/
theorem mem_polynomialIntegral_iff (p : List FiniteRatio) {a b : FiniteRatio} (h : Le a b)
    (x : FiniteRatio) : Iff (∀ k, Mem x (polynomialIntegral p a b k))
      (Equivalent x ((value (antiderivative p) b).sub (value (antiderivative p) a))) :=
  have all : ∀ k, Mem ((value (antiderivative p) b).sub (value (antiderivative p) a))
      (polynomialIntegral p a b k) := fun _ => antiderivative_mem_enclosure_horner p a b _
  Iff.intro (fun hx => RatioInterval.Sequence.equivalent_of_mem
      (isDyadic_polynomialIntegral p h) hx all)
    (fun e k => RatioInterval.mem_congr (equivalent_symm e) (all k))

end Omega.Integral
