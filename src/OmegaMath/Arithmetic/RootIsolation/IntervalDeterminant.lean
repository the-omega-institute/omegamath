/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.CharacteristicPolynomial
public import OmegaMath.Algebra.Determinant.Related
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Convergent
public import OmegaMath.Arithmetic.RootIsolation.Vanish

/-!
Omega original.

Real eigenvalues of a rational matrix of any size. A sequence of rational intervals is a real
eigenvalue when it is a real root of the characteristic polynomial. This holds if and only if at
every level the determinant of `x 1 - m`, evaluated with interval operations on the entries,
contains zero, so the characteristic polynomial need not be expanded.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open FiniteRatio (Le Lt Equivalent zero equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside point Same mem_iff_of_ordered mem_of_inside)
open RatioInterval.Sequence (IsDyadic Convergent convergent_const)
open RatioPolynomial (IsRoot Vanishes value)
open Determinant (charpoly det pick shifted Respected det_related entry_related pick_related)

/-- A sequence of rational intervals is a real eigenvalue of the rational matrix `m` of size `n`
when it is a real root of the characteristic polynomial. -/
def IsEigenvalue (n : Nat) (m : Nat → Nat → FiniteRatio) (x : Nat → RatioInterval) : Prop :=
  IsRoot (charpoly rationalRing n m) x

/-! ### Determinants of interval matrices -/

/-- The operations on rational intervals. They do not satisfy the laws of a ring. -/
def intervalOps : CommRingOps RatioInterval Same :=
  ⟨fun b => point (rationalRing.constant b), RatioInterval.add, RatioInterval.mul,
    RatioInterval.neg⟩

/-- The determinant of `I 1 - m` for a rational interval `I`, evaluated with the operations on
intervals. -/
def detEnclosure (n : Nat) (m : Nat → Nat → FiniteRatio) (I : RatioInterval) : RatioInterval :=
  det intervalOps n (shifted intervalOps I (fun i j => point (m i j)))

/-- The interval is ordered and contains the ratio. -/
def Encloses (v : FiniteRatio) (I : RatioInterval) : Prop := And (RatioInterval.Ordered I) (Mem v I)

/-- The operations on intervals enclose the operations on their points. -/
theorem respected_encloses : Respected rationalRing intervalOps Encloses :=
  ⟨⟨RatioInterval.ordered_point _, RatioInterval.mem_point _⟩,
    ⟨RatioInterval.ordered_point _, RatioInterval.mem_point _⟩,
    fun h h' => ⟨RatioInterval.ordered_add h.left h'.left,
      RatioInterval.mem_add_of_ordered h.left h'.left h.right h'.right⟩,
    fun h h' => ⟨RatioInterval.ordered_mul _ _, RatioInterval.mem_mul h.right h'.right⟩,
    fun h => ⟨(RatioInterval.ordered_neg_iff _).mpr h.left, RatioInterval.mem_neg_iff.mpr h.right⟩⟩

/-- For every point `y` of an ordered interval `I`, the determinant evaluated with interval
operations is an ordered interval that contains the value of the characteristic polynomial at
`y`. -/
theorem value_mem_detEnclosure (n : Nat) (m : Nat → Nat → FiniteRatio) {I : RatioInterval}
    (o : RatioInterval.Ordered I) {y : FiniteRatio} (hy : Mem y I) :
    Encloses (value (charpoly rationalRing n m) y) (detEnclosure n m I) :=
  have h : Encloses (det rationalRing n (shifted rationalRing y m)) (detEnclosure n m I) :=
    det_related respected_encloses n (entry_related respected_encloses ⟨o, hy⟩
      (fun i j => ⟨RatioInterval.ordered_point (m i j), RatioInterval.mem_point (m i j)⟩))
  ⟨h.left, RatioInterval.mem_congr
    (equivalent_symm (Determinant.eval_charpoly rationalRingLaws n m y)) h.right⟩

/-! ### Sequences -/

/-- The operations on sequences of rational intervals, level by level. -/
def sequenceOps : CommRingOps (Nat → RatioInterval) RatioInterval.Sequence.Same :=
  ⟨fun b => RatioInterval.Sequence.const (rationalRing.constant b), RatioInterval.Sequence.add,
    RatioInterval.Sequence.mul, RatioInterval.Sequence.neg⟩

/-- The operations on sequences respect convergence. -/
theorem respected_convergent :
    Respected sequenceOps sequenceOps (fun I _ => Convergent I) :=
  ⟨convergent_const _, convergent_const _, Convergent.add, Convergent.mul, Convergent.neg⟩

/-- Along a convergent sequence of intervals the determinants of `x 1 - m`, evaluated with interval
operations, form a convergent sequence. -/
theorem convergent_detEnclosure (n : Nat) (m : Nat → Nat → FiniteRatio) {x : Nat → RatioInterval}
    (h : Convergent x) : Convergent (fun k => detEnclosure n m (x k)) :=
  let M := shifted sequenceOps x (fun i j _ => point (m i j))
  have all : Convergent (det sequenceOps n M) :=
    det_related respected_convergent n (m' := M) (entry_related respected_convergent (y' := x) h
      (m' := fun i j _ => point (m i j)) (fun i j => convergent_const (m i j)))
  have level : ∀ k, Eq (det sequenceOps n M k) (detEnclosure n m (x k)) := fun k =>
    have respected : Respected sequenceOps intervalOps (fun I J => Eq (I k) J) :=
      ⟨rfl, rfl, fun h h' => congr (congrArg RatioInterval.add h) h',
        fun h h' => congr (congrArg RatioInterval.mul h) h', fun h => congrArg RatioInterval.neg h⟩
    det_related respected n (entry_related respected rfl (fun _ _ => rfl))
  ⟨fun k => Eq.subst (motive := RatioInterval.Ordered) (level k) (all.ordered k),
    fun k l h => Eq.subst (motive := fun I => Inside I (detEnclosure n m (x k))) (level l)
      (Eq.subst (motive := fun I => Inside (det sequenceOps n M l) I) (level k) (all.nested k l h)),
    fun ε hε =>
      let ⟨k, hk⟩ := all.shrinks ε hε
      ⟨k, Eq.subst (motive := fun I => Le (RatioInterval.width I) ε) (level k) hk⟩⟩

/-- **Real eigenvalues without expansion of the polynomial.** An ordered nested sequence of rational
intervals at the dyadic rate is a real eigenvalue of a rational matrix if and only if at every level
the determinant of `x 1 - m`, evaluated with interval operations, contains zero. -/
theorem isEigenvalue_iff (n : Nat) (m : Nat → Nat → FiniteRatio) {x : Nat → RatioInterval}
    (hx : IsDyadic x) :
    Iff (IsEigenvalue n m x) (∀ k, Mem zero (detEnclosure n m (x k))) :=
  let p := charpoly rationalRing n m
  have c := convergent_detEnclosure n m hx.convergent
  Iff.intro
    (fun h k =>
      have near : ∀ ε, Lt zero ε → Exists fun v => And (Le v.abs ε)
          (And (Le (detEnclosure n m (x k)).lower v) (Le v (detEnclosure n m (x k)).upper)) :=
        fun ε hε =>
          let ⟨N, hN⟩ := h.vanishes ε hε
          let l := Nat.max N k
          let y := (x l).lower
          ⟨value p y, hN l (Nat.le_max_left N k) y (RatioInterval.mem_lower _),
            (mem_iff_of_ordered (c.ordered k)).mp (value_mem_detEnclosure n m (hx.ordered k)
              (mem_of_inside (hx.ordered l) (hx.nested k l (Nat.le_max_right N k))
                (RatioInterval.mem_lower _))).right⟩
      (mem_iff_of_ordered (c.ordered k)).mpr ⟨
        RatioPolynomial.le_zero_of_forall_pos (fun ε hε =>
          let ⟨_, small, inside⟩ := near ε hε
          FiniteRatio.le_trans inside.left (FiniteRatio.abs_le_iff.mp small).right),
        FiniteRatio.le_congr (equivalent_refl zero) (FiniteRatio.neg_neg _) (FiniteRatio.neg_nonneg
          (RatioPolynomial.le_zero_of_forall_pos (fun ε hε =>
          let ⟨_, small, inside⟩ := near ε hε
          FiniteRatio.le_trans (FiniteRatio.neg_le_neg inside.right)
            (FiniteRatio.le_congr (equivalent_refl _) (FiniteRatio.neg_neg ε)
              (FiniteRatio.neg_le_neg (FiniteRatio.abs_le_iff.mp small).left)))))⟩)
    (fun h => RatioPolynomial.isRoot_of_small hx (fun _ hε N =>
      let ⟨k, hk, small⟩ := c.beyond hε N
      ⟨k, hk, RatioPolynomial.abs_le_of_zero_mem
        ((mem_iff_of_ordered (c.ordered k)).mp (value_mem_detEnclosure n m (hx.ordered k)
          (RatioInterval.mem_lower (x k))).right)
        ((mem_iff_of_ordered (c.ordered k)).mp (h k))
        (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
          (RatioInterval.Sequence.abs_width_of_ordered (c.ordered k))) small.left)⟩))

end Omega.RationalMatrix
