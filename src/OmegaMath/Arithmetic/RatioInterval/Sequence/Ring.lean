/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Basic
public import OmegaMath.Arithmetic.RatioInterval.Members
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Dyadic
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Inverse
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Overlap

/-!
Omega original.

Real numbers as ordered nested sequences of rational intervals of width at most `2 ^ -k` at the
level `k`. Two of them are equal when they overlap at every level. With sums and products read at a
later level of the arguments they form a commutative ring that contains the ratios, and a number
with an interval that avoids zero has a computed inverse. Every law follows from the same law for
ratios: an interval of each side contains, from some index on, the value of that side at rational
numbers that approximate the arguments.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence

open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)

/-! ### Rational approximations -/

/-- From some index on, the ratios of the sequence `s` lie in each interval of `x`. -/
def Approximates (s : Nat → FiniteRatio) (x : Nat → RatioInterval) : Prop :=
  ∀ k, Exists (fun N => ∀ n, Nat.le N n → Inside (point (s n)) (x k))

namespace Approximates

variable {s t : Nat → FiniteRatio} {x y : Nat → RatioInterval}

/-- The lower endpoints of an ordered nested sequence approximate it. -/
theorem lower (o : Ordered x) (h : Nested x) : Approximates (fun n => (x n).lower) x :=
  fun k => ⟨k, fun n l => And.intro (h k n l).left (FiniteRatio.le_trans (o n) (h k n l).right)⟩

/-- A ratio approximates its constant sequence. -/
theorem const (c : FiniteRatio) : Approximates (fun _ => c) (const c) :=
  fun _ => ⟨Nat.zero, fun _ _ => inside_refl (point c)⟩

/-- The same ratios approximate every selection of levels. -/
theorem sample (h : Approximates s x) (f : Nat → Nat) : Approximates s (sample f x) :=
  fun k => h (f k)

/-- Sums approximate sums. -/
theorem add (h : Approximates s x) (g : Approximates t y) :
    Approximates (fun n => (s n).add (t n)) (add x y) := fun k =>
  (h k).elim (fun M hM => (g k).elim (fun N hN => ⟨Nat.max M N, fun n l =>
    have a := hM n (Nat.le_trans (Nat.le_max_left M N) l)
    have b := hN n (Nat.le_trans (Nat.le_max_right M N) l)
    And.intro (FiniteRatio.add_le_add a.left b.left) (FiniteRatio.add_le_add a.right b.right)⟩))

/-- Negatives approximate negatives. -/
theorem neg (h : Approximates s x) : Approximates (fun n => (s n).neg) (neg x) := fun k =>
  (h k).elim (fun N hN => ⟨N, fun n l =>
    And.intro (FiniteRatio.neg_le_neg (hN n l).right) (FiniteRatio.neg_le_neg (hN n l).left)⟩)

/-- Products approximate products. -/
theorem mul (h : Approximates s x) (g : Approximates t y) :
    Approximates (fun n => (s n).mul (t n)) (mul x y) := fun k =>
  (h k).elim (fun M hM => (g k).elim (fun N hN => ⟨Nat.max M N, fun n l =>
    (mem_iff_of_ordered (ordered_mul (x k) (y k))).mp
      (mem_mul (mem_iff.mpr (Or.inl (hM n (Nat.le_trans (Nat.le_max_left M N) l))))
        (mem_iff.mpr (Or.inl (hN n (Nat.le_trans (Nat.le_max_right M N) l)))))⟩))

/-- Inverses approximate the inverse of a sequence that avoids zero. -/
theorem inv (h : Approximates s x) (away : AvoidsZero x) :
    Approximates (fun n => (s n).inv) (inv x) := fun k =>
  (h k).elim (fun N hN => ⟨N, fun n l =>
    have i := hN n l
    have sign : RatioInterval.AvoidsZero (point (s n)) := (away k).elim
      (fun p => Or.inl (have q := FiniteRatio.lt_of_lt_of_le p.left i.left; And.intro q q))
      (fun p => Or.inr (have q := FiniteRatio.lt_of_le_of_lt i.right p.right; And.intro q q))
    (inside_inv_iff sign (away k)).mpr i⟩)

/-- If the approximating ratios of two sequences are equal from some index on, the sequences
overlap. -/
theorem overlap (h : Approximates s x) (g : Approximates t y) {N : Nat}
    (e : ∀ n, Nat.le N n → Equivalent (s n) (t n)) : Overlap x y := fun k =>
  (h k).elim (fun P hP => (g k).elim (fun Q hQ =>
    let n := Nat.max N (Nat.max P Q)
    have a := hP n (Nat.le_trans (Nat.le_max_left P Q) (Nat.le_max_right N _))
    have b := hQ n (Nat.le_trans (Nat.le_max_right P Q) (Nat.le_max_right N _))
    have same := e n (Nat.le_max_left N _)
    And.intro
      (FiniteRatio.le_trans a.left (FiniteRatio.le_congr (equivalent_symm same)
        (equivalent_refl _) b.right))
      (FiniteRatio.le_trans b.left (FiniteRatio.le_congr same (equivalent_refl _) a.right))))

end Approximates

/-! ### The ring -/

/-- A real number: an ordered nested sequence of rational intervals of width at most `2 ^ -k` at
the level `k`. -/
abbrev RealNumber : Type := Subtype IsDyadic

namespace RealNumber

/-- Equality of real numbers: the intervals overlap at every level. -/
def Equal (x y : RealNumber) : Prop := Overlap x.val y.val

/-- The real number of a ratio. -/
def ofRatio (c : FiniteRatio) : RealNumber := ⟨const c, isDyadic_const c⟩

/-- The sum, read one level later in the arguments. -/
def add (x y : RealNumber) : RealNumber := ⟨_, isDyadic_add x.property y.property⟩

/-- The negative. -/
def neg (x : RealNumber) : RealNumber := ⟨_, isDyadic_neg x.property⟩

/-- The product, read later in each argument by a number of levels that bounds the other one. -/
def mul (x y : RealNumber) : RealNumber := ⟨_, isDyadic_mul_magnitudeLevel x.property y.property⟩

/-- The inverse of a number whose interval at the level `N` avoids zero. -/
def inv (x : RealNumber) (N : Nat) (h : RatioInterval.AvoidsZero (x.val N)) : RealNumber :=
  ⟨_, (isDyadic_inv_gapLevel x.property h).right⟩

/-- The lower endpoint at the level `n`. -/
def approximation (x : RealNumber) (n : Nat) : FiniteRatio := (x.val n).lower

/-- The lower endpoints approximate the number. -/
theorem approximates (x : RealNumber) : Approximates x.approximation x.val :=
  Approximates.lower x.property.ordered x.property.nested

/-- Sums approximate the sum. -/
theorem approximates_add {x y : RealNumber} {s t : Nat → FiniteRatio}
    (h : Approximates s x.val) (g : Approximates t y.val) :
    Approximates (fun n => (s n).add (t n)) (add x y).val := (h.sample _).add (g.sample _)

/-- Products approximate the product. -/
theorem approximates_mul {x y : RealNumber} {s t : Nat → FiniteRatio}
    (h : Approximates s x.val) (g : Approximates t y.val) :
    Approximates (fun n => (s n).mul (t n)) (mul x y).val := (h.sample _).mul (g.sample _)

/-- Negatives approximate the negative. -/
theorem approximates_neg {x : RealNumber} {s : Nat → FiniteRatio} (h : Approximates s x.val) :
    Approximates (fun n => (s n).neg) (neg x).val := h.neg

/-- The operations of the ring of real numbers. -/
def ring : CommRingOps RealNumber Equal where
  constant := fun b => ofRatio (rationalRing.constant b)
  add := add
  mul := mul
  neg := neg

/-- **The ring of real numbers.** The ordered nested sequences of rational intervals of width at
most `2 ^ -k` at the level `k` form a commutative ring. -/
theorem ringLaws : ring.Laws :=
  have R := rationalRingLaws
  have a := approximates
  have same {x y : RealNumber} {s t : Nat → FiniteRatio} (h : Approximates s x.val)
      (g : Approximates t y.val) (e : ∀ n, Equivalent (s n) (t n)) : Equal x y :=
    h.overlap g (N := Nat.zero) (fun n _ => e n)
  CommRingOps.Laws.intro
    (fun x => overlap_self_iff.mpr x.property.ordered)
    (fun h => overlap_symm h)
    (fun {x y z} h g => overlap_trans x.property.nested y.property.rate z.property.nested h g)
    (fun {x y z w} h g => fun k => RatioInterval.overlap_add
      (overlap_sample x.property.nested y.property.nested h _ _ k)
      (overlap_sample z.property.nested w.property.nested g _ _ k))
    (fun {x y z w} h g => fun k => RatioInterval.overlap_mul
      (overlap_sample x.property.nested y.property.nested h _ _ k)
      (overlap_sample z.property.nested w.property.nested g _ _ k))
    (fun h => fun k => overlap_neg_iff.mpr (h k))
    (fun x y => same (approximates_add (a x) (a y)) (approximates_add (a y) (a x))
      (fun _ => R.add_comm _ _))
    (fun x y z => same (approximates_add (approximates_add (a x) (a y)) (a z))
      (approximates_add (a x) (approximates_add (a y) (a z))) (fun _ => R.add_assoc _ _ _))
    (fun x => same (approximates_add (a x) (Approximates.const zero)) (a x)
      (fun _ => R.add_zero _))
    (fun x => same (approximates_add (a x) (approximates_neg (a x))) (Approximates.const zero)
      (fun _ => R.add_neg _))
    (fun x y => same (approximates_mul (a x) (a y)) (approximates_mul (a y) (a x))
      (fun _ => R.mul_comm _ _))
    (fun x y z => same (approximates_mul (approximates_mul (a x) (a y)) (a z))
      (approximates_mul (a x) (approximates_mul (a y) (a z))) (fun _ => R.mul_assoc _ _ _))
    (fun x => same (approximates_mul (a x) (Approximates.const one)) (a x)
      (fun _ => R.mul_one _))
    (fun x => same (approximates_mul (a x) (Approximates.const zero)) (Approximates.const zero)
      (fun _ => R.mul_zero _))
    (fun x y z => same (approximates_mul (a x) (approximates_add (a y) (a z)))
      (approximates_add (approximates_mul (a x) (a y)) (approximates_mul (a x) (a z)))
      (fun _ => R.mul_add _ _ _))

/-- The ratios embed into the real numbers as a ring. -/
theorem ofRatio_isHom :
    rationalRing.toCommSemiringOps.IsHom ring.toCommSemiringOps ofRatio :=
  have c := Approximates.const
  And.intro
    (fun a b h => (c a).overlap (c b) (N := Nat.zero) (fun _ _ => h))
    (And.intro (And.intro (ringLaws.refl ring.zero) (ringLaws.refl ring.one))
      (And.intro
        (fun a b => (c (a.add b)).overlap (approximates_add (x := ofRatio a) (y := ofRatio b)
          (c a) (c b)) (N := Nat.zero) (fun _ _ => equivalent_refl _))
        (fun a b => (c (a.mul b)).overlap (approximates_mul (x := ofRatio a) (y := ofRatio b)
          (c a) (c b)) (N := Nat.zero) (fun _ _ => equivalent_refl _))))

/-- Two ratios are equal as real numbers only if they are equal. -/
theorem ofRatio_injective {a b : FiniteRatio} (h : Equal (ofRatio a) (ofRatio b)) :
    Equivalent a b := FiniteRatio.le_antisymm (h Nat.zero).left (h Nat.zero).right

/-- A number with an interval that avoids zero times its computed inverse is one. -/
theorem mul_inv (x : RealNumber) (N : Nat) (h : RatioInterval.AvoidsZero (x.val N)) :
    Equal (mul x (inv x N h)) (ofRatio one) :=
  have away := (isDyadic_inv_gapLevel x.property h).left
  have b : Approximates (fun n => (x.approximation n).inv) (inv x N h).val :=
    (x.approximates.sample _).inv (avoids_inv_iff.mp away)
  (x.approximates N).elim (fun M hM =>
    (approximates_mul x.approximates b).overlap (Approximates.const one) (N := M) (fun n l =>
      FiniteRatio.mul_inv_cancel_of_ne (fun z => h.elim
        (fun p => FiniteRatio.ne_zero_of_pos
          (FiniteRatio.lt_of_lt_of_le p.left (hM n l).left) z)
        (fun p => FiniteRatio.lt_iff_not_le.mp
          (FiniteRatio.lt_of_le_of_lt (hM n l).right p.right)
          (FiniteRatio.ge_of_equivalent z)))))

end RealNumber

end Omega.RatioInterval.Sequence
