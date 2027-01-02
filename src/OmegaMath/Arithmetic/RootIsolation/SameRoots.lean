/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Ring.Comaximal
public import OmegaMath.Algebra.Semiring.Polynomial.Ring
public import OmegaMath.Arithmetic.RootIsolation.Vanish

/-!
Omega original.

Real roots of products of polynomials with rational coefficients. A real root of a divisor is a
real root of the product, and a real root of a power is a real root of the base. Hence a polynomial
and a divisor of it whose power it divides have the same real roots.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)
open RatioInterval (Mem mem_of_inside mem_lower magnitude)
open RatioInterval.Sequence (IsDyadic)
open CoeffList (Same)

/-- The ring of polynomials with rational coefficients. -/
abbrev polynomials : CommRingOps (List FiniteRatio) (Same ratios) :=
  CoeffList.polyRing rationalRing

/-- The polynomials with rational coefficients form a commutative ring. -/
theorem polynomialsLaws : polynomials.Laws := CoeffList.polyRingLaws rationalRingLaws

/-! ### Values of products and powers -/

/-- Equal polynomials have equal values. -/
theorem value_same {p q : List FiniteRatio} (h : Same ratios p q) (y : FiniteRatio) :
    Equivalent (value p y) (value q y) :=
  CoeffList.aeval_congr ratiosLaws ratiosLaws (ratios.isHom_id ratiosLaws) h (equivalent_refl y)

/-- The value of a product is the product of the values. -/
theorem value_mul (p q : List FiniteRatio) (y : FiniteRatio) :
    Equivalent (value (polynomials.mul p q) y) ((value p y).mul (value q y)) :=
  CoeffList.aeval_mul ratiosLaws (ratios.isHom_id ratiosLaws) p q y

/-- The value of a sum is the sum of the values. -/
theorem value_add (p q : List FiniteRatio) (y : FiniteRatio) :
    Equivalent (value (polynomials.add p q) y) ((value p y).add (value q y)) :=
  CoeffList.aeval_add ratiosLaws (ratios.isHom_id ratiosLaws) p q y

/-- The value of the polynomial one is one. -/
theorem value_one (y : FiniteRatio) : Equivalent (value polynomials.one y) one :=
  CoeffList.aeval_C ratiosLaws one y

/-- The value of a power is the power of the value. -/
theorem value_pow (p : List FiniteRatio) (n : Nat) (y : FiniteRatio) :
    Equivalent (value (polynomials.toCommSemiringOps.pow p n) y) (ratios.pow (value p y) n) :=
  Nat.rec (motive := fun n => Equivalent (value (polynomials.toCommSemiringOps.pow p n) y)
      (ratios.pow (value p y) n)) (value_one y)
    (fun n ih => equivalent_trans (value_mul p (polynomials.toCommSemiringOps.pow p n) y)
      (FiniteRatio.mul_congr (equivalent_refl (value p y)) ih)) n

/-! ### Functions that tend to zero -/

/-- Functions with equal values tend to zero along the same sequences. -/
theorem Vanishes.congr {f g : FiniteRatio → FiniteRatio} {x : Nat → RatioInterval}
    (h : ∀ y, Equivalent (f y) (g y)) (hf : Vanishes f x) : Vanishes g x :=
  fun ε hε => (hf ε hε).elim (fun N hN => ⟨N, fun k hk y hy =>
    FiniteRatio.le_congr (FiniteRatio.abs_congr (h y)) (equivalent_refl ε) (hN k hk y hy)⟩)

/-- If `f` tends to zero along `x` and `|g|` is at most `M |f|` from some level on, then `g` tends
to zero along `x`. -/
theorem Vanishes.of_le {f g : FiniteRatio → FiniteRatio} {x : Nat → RatioInterval}
    (hf : Vanishes f x) (M : FiniteRatio) (N : Nat)
    (h : ∀ k, Nat.le N k → ∀ y, Mem y (x k) → Le (g y).abs ((f y).abs.mul M)) : Vanishes g x :=
  fun _ hε => (FiniteRatio.exists_pos_mul_lt M.abs hε).elim (fun δ hδ =>
    (hf δ hδ.left).elim (fun K hK => ⟨Nat.max N K, fun k hk y hy =>
      FiniteRatio.le_trans (h k (Nat.le_trans (Nat.le_max_left N K) hk) y hy)
        (FiniteRatio.le_trans
          (FiniteRatio.le_trans
            (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.abs_nonneg (f y))
              (FiniteRatio.le_abs_self M))
            (FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.abs_nonneg M)
              (hK k (Nat.le_trans (Nat.le_max_right N K) hk) y hy)))
          (FiniteRatio.le_of_lt hδ.right.right))⟩))

/-- A bound for the absolute values of a polynomial at the rational points of all intervals of an
ordered nested sequence. -/
def valueBound (p : List FiniteRatio) (x : Nat → RatioInterval) : FiniteRatio :=
  value (absolute p) (x Nat.zero).magnitude

/-- The absolute values of a polynomial along an ordered nested sequence stay bounded. -/
theorem abs_value_le_valueBound (p : List FiniteRatio) {x : Nat → RatioInterval} (hx : IsDyadic x)
    (k : Nat) {y : FiniteRatio} (hy : Mem y (x k)) : Le (value p y).abs (valueBound p x) :=
  abs_value_le (dominated_absolute p) (RatioInterval.abs_le_magnitude
    (mem_of_inside (hx.ordered k) (hx.nested Nat.zero k (Nat.zero_le k)) hy))

/-! ### Divisors and powers -/

/-- A real root of a polynomial is a real root of all its multiples. -/
theorem IsRoot.of_divides {p q : List FiniteRatio} {x : Nat → RatioInterval} (h : IsRoot q x)
    (hd : polynomials.Divides q p) : IsRoot p x :=
  hd.elim (fun s hs => isRoot_iff_vanishes.mpr (And.intro h.isDyadic
    (h.vanishes.of_le (valueBound s x) Nat.zero (fun k _ y hy =>
      FiniteRatio.le_trans
        (FiniteRatio.le_of_equivalent (equivalent_trans
          (FiniteRatio.abs_congr (equivalent_trans (value_same hs y) (value_mul q s y)))
          (FiniteRatio.abs_mul (value q y) (value s y))))
        (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.abs_nonneg (value q y))
          (abs_value_le_valueBound s h.isDyadic k hy))))))

/-- A real root of a polynomial is a real root of every polynomial equal to it. -/
theorem IsRoot.of_same {p q : List FiniteRatio} {x : Nat → RatioInterval} (h : IsRoot p x)
    (e : Same ratios p q) : IsRoot q x :=
  h.of_divides (CommRingOps.Divides.of_eqv polynomialsLaws e)

private theorem pow_pos {a : FiniteRatio} (h : Lt zero a) (n : Nat) : Lt zero (ratios.pow a n) :=
  Nat.rec (motive := fun n => Lt zero (ratios.pow a n)) FiniteRatio.zero_lt_one
    (fun _ ih => FiniteRatio.mul_pos h ih) n

private theorem pow_le_abs_pow {a b : FiniteRatio} (ha : Lt zero a) (h : Le a b.abs) (n : Nat) :
    Le (ratios.pow a n) (ratios.pow b n).abs :=
  Nat.rec (motive := fun n => Le (ratios.pow a n) (ratios.pow b n).abs)
    (FiniteRatio.le_abs_self one)
    (fun n ih => FiniteRatio.le_trans
      (FiniteRatio.mul_le_mul h ih (FiniteRatio.le_of_lt (pow_pos ha n))
        (FiniteRatio.abs_nonneg b))
      (FiniteRatio.ge_of_equivalent (FiniteRatio.abs_mul b (ratios.pow b n)))) n

/-- A real root of a power of a polynomial is a real root of the polynomial. -/
theorem IsRoot.of_pow {q : List FiniteRatio} {x : Nat → RatioInterval} {n : Nat}
    (h : IsRoot (polynomials.toCommSemiringOps.pow q n) x) : IsRoot q x :=
  isRoot_iff_vanishes.mpr (And.intro h.isDyadic (fun ε hε =>
    have pos := pow_pos hε n
    have small : Lt (ratios.pow ε n).half (ratios.pow ε n) := FiniteRatio.lt_congr
      (equivalent_refl _) (FiniteRatio.half_add_half _)
      (FiniteRatio.lt_add_of_pos (FiniteRatio.half_pos pos) (ratios.pow ε n).half)
    (h.vanishes _ (FiniteRatio.half_pos pos)).elim (fun N hN => ⟨N, fun k hk y hy =>
      (FiniteRatio.lt_or_le ε (value q y).abs).elim
        (fun above => False.elim (FiniteRatio.lt_irrefl _ (FiniteRatio.lt_of_le_of_lt
          (FiniteRatio.le_trans (pow_le_abs_pow hε (FiniteRatio.le_of_lt above) n)
            (FiniteRatio.le_trans
              (FiniteRatio.ge_of_equivalent (FiniteRatio.abs_congr (value_pow q n y)))
              (hN k hk y hy))) small)))
        (fun below => below)⟩)))

/-- A polynomial and a divisor of it whose power it divides have the same real roots. -/
theorem isRoot_iff_of_divides {p q : List FiniteRatio} {n : Nat} (hq : polynomials.Divides q p)
    (hp : polynomials.Divides p (polynomials.toCommSemiringOps.pow q n))
    (x : Nat → RatioInterval) : Iff (IsRoot q x) (IsRoot p x) :=
  Iff.intro (fun h => h.of_divides hq) (fun h => (h.of_divides hp).of_pow)

end Omega.RatioPolynomial
