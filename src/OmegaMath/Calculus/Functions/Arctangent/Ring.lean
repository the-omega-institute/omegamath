/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.QuadraticExt.Polynomial.Combination
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Ring
public import OmegaMath.Calculus.Functions.Elementary.Agreement

/-!
Omega original.

Two commutative rings for calculations with values of functions. The convergent sequences of
intervals form a ring with the operations taken level by level, where two sequences are equal when
they overlap. The stream functions on an interval `D` form a ring, where two functions are equal
when their values overlap at every rational point of `D`. Identities in both rings follow from
identities of polynomials.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence

open FiniteRatio (Equivalent equivalent_refl)

/-- The ordered nested sequences of intervals whose widths become arbitrarily small. -/
abbrev ConvergentSequence : Type := Subtype Convergent

/-- The operations on convergent sequences, level by level. Two sequences are equal when they
overlap. -/
def convergentRing : CommRingOps ConvergentSequence (fun x y => Overlap x.val y.val) where
  constant b := ⟨const (rationalRing.constant b), convergent_const _⟩
  add x y := ⟨add x.val y.val, x.property.add y.property⟩
  mul x y := ⟨mul x.val y.val, x.property.mul y.property⟩
  neg x := ⟨neg x.val, x.property.neg⟩

/-- The convergent sequences of intervals form a commutative ring. -/
theorem convergentRingLaws : convergentRing.Laws :=
  have R := rationalRingLaws
  have a (x : ConvergentSequence) : Approximates (fun n => (x.val n).lower) x.val :=
    Approximates.lower x.property.ordered x.property.nested
  have same {x y : ConvergentSequence} {s t : Nat → FiniteRatio} (h : Approximates s x.val)
      (g : Approximates t y.val) (e : ∀ n, Equivalent (s n) (t n)) : Overlap x.val y.val :=
    h.overlap g (N := Nat.zero) (fun n _ => e n)
  CommRingOps.Laws.intro
    (fun x => overlap_self_iff.mpr x.property.ordered)
    (fun h => overlap_symm h)
    (fun {x y z} h g => overlap_trans_of_convergent x.property.nested y.property z.property.nested
      h g)
    (fun h g => overlap_add h g)
    (fun h g k => RatioInterval.overlap_mul (h k) (g k))
    (fun h => overlap_neg h)
    (fun x y => same ((a x).add (a y)) ((a y).add (a x)) (fun _ => R.add_comm _ _))
    (fun x y z => same (((a x).add (a y)).add (a z)) ((a x).add ((a y).add (a z)))
      (fun _ => R.add_assoc _ _ _))
    (fun x => same ((a x).add (Approximates.const _)) (a x) (fun _ => R.add_zero _))
    (fun x => same ((a x).add (a x).neg) (Approximates.const _) (fun _ => R.add_neg _))
    (fun x y => same ((a x).mul (a y)) ((a y).mul (a x)) (fun _ => R.mul_comm _ _))
    (fun x y z => same (((a x).mul (a y)).mul (a z)) ((a x).mul ((a y).mul (a z)))
      (fun _ => R.mul_assoc _ _ _))
    (fun x => same ((a x).mul (Approximates.const _)) (a x) (fun _ => R.mul_one _))
    (fun x => same ((a x).mul (Approximates.const _)) (Approximates.const _)
      (fun _ => R.mul_zero _))
    (fun x y z => same ((a x).mul ((a y).add (a z))) (((a x).mul (a y)).add ((a x).mul (a z)))
      (fun _ => R.mul_add _ _ _))

/-- The sequence with a rational value, as an element of the ring. -/
def constantSequence (c : FiniteRatio) : ConvergentSequence := ⟨const c, convergent_const c⟩

/-- Equal ratios have equal constant sequences. -/
theorem overlap_const {a b : FiniteRatio} (h : Equivalent a b) : Overlap (const a) (const b) :=
  fun _ => And.intro (FiniteRatio.le_of_equivalent h) (FiniteRatio.ge_of_equivalent h)

/-- Constant sequences overlap only if their ratios are equal. -/
theorem equivalent_of_overlap_const {a b : FiniteRatio} (h : Overlap (const a) (const b)) :
    Equivalent a b := FiniteRatio.le_antisymm (h Nat.zero).left (h Nat.zero).right

/-- The sum of two constant sequences is the constant sequence of the sum. -/
theorem overlap_const_add (a b : FiniteRatio) :
    Overlap (const (a.add b)) (add (const a) (const b)) :=
  overlap_const (equivalent_refl (a.add b))

/-- The product of two constant sequences is the constant sequence of the product. -/
theorem overlap_const_mul (a b : FiniteRatio) :
    Overlap (const (a.mul b)) (mul (const a) (const b)) :=
  (Approximates.const (a.mul b)).overlap ((Approximates.const a).mul (Approximates.const b))
    (N := Nat.zero) (fun _ _ => equivalent_refl _)

end Omega.RatioInterval.Sequence

namespace Omega.Integral.StreamExtension

open RatioInterval (Inside point inside_refl)
open RatioInterval.Sequence (ConvergentSequence convergentRing convergentRingLaws)

variable {D : RatioInterval}

/-- The value of a function at a rational point of its domain, as an element of the ring of
convergent sequences. -/
def element (F : StreamExtension D) {x : FiniteRatio} (h : Inside (point x) D) :
    ConvergentSequence := ⟨F.value x, F.convergent_value h⟩

/-- The operations on the stream functions on `D`. Two functions are equal when they agree at the
rational points of `D`. -/
def functionRing (D : RatioInterval) :
    CommRingOps (StreamExtension D) (fun F G => F.Agree G D) where
  constant b := constant D (rationalRing.constant b)
  add F G := F.add G
  mul F G := F.mul G
  neg F := F.neg

/-- The stream functions on `D` form a commutative ring. -/
theorem functionRingLaws (D : RatioInterval) : (functionRing D).Laws :=
  have R := convergentRingLaws
  CommRingOps.Laws.intro
    (fun F _ h => R.refl (F.element h))
    (fun e x h => RatioInterval.Sequence.overlap_symm (e x h))
    (fun {F G H} e g x h => R.trans (a := F.element h) (b := G.element h) (c := H.element h)
      (e x h) (g x h))
    (fun e g x h => RatioInterval.Sequence.overlap_add (e x h) (g x h))
    (fun e g x h k => RatioInterval.overlap_mul (e x h k) (g x h k))
    (fun e x h => RatioInterval.Sequence.overlap_neg (e x h))
    (fun F G _ h => R.add_comm (F.element h) (G.element h))
    (fun F G H _ h => R.add_assoc (F.element h) (G.element h) (H.element h))
    (fun F _ h => R.add_zero (F.element h))
    (fun F _ h => R.add_neg (F.element h))
    (fun F G _ h => R.mul_comm (F.element h) (G.element h))
    (fun F G H _ h => R.mul_assoc (F.element h) (G.element h) (H.element h))
    (fun F _ h => R.mul_one (F.element h))
    (fun F _ h => R.mul_zero (F.element h))
    (fun F G H _ h => R.mul_add (F.element h) (G.element h) (H.element h))

/-- If a function has the values of `F` and a derivative `f`, every function that agrees with `f` is
a derivative as well. -/
theorem Primitive.transfer {f g F G : StreamExtension D} (h : f.Primitive F.value D)
    (a : f.Agree g D) (b : F.Agree G D) : g.Primitive G.value D :=
  have i : Inside D D := inside_refl D
  (h.of_agree i i (fun _ hx => F.convergent_value hx) a).of_overlap i
    (fun _ hx => F.convergent_value hx) (fun _ hx => G.convergent_value hx) b

end Omega.Integral.StreamExtension
