module
public import Lean
import Lean.Replay
import all OmegaChecks.InitCompiler.ProofRules
import all OmegaChecks.InitPort.Alternatives.GrindRing
import all Lean.Util.CollectAxioms
public import OmegaChecks.InitInventory.Logic

public section

open Lean
namespace OmegaChecks.InitBoundaries
universe u v w z

namespace WeakRingOrder

open Lean.Grind Std

def PositiveMultipliers : Prop := ∀ {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] {a b c : R}, 0 < c → a ≤ b → a*c ≤ b*c

theorem fromPosRight (f : type_of% @Field.IsOrdered.mul_le_mul_iff_of_pos_right.{u}) :
    PositiveMultipliers.{u} := fun {_} _ _ _ _ _ _ {_ _ _} h => (f h).mpr

theorem fromPosLeft (f : type_of% @Field.IsOrdered.mul_le_mul_iff_of_pos_left.{u}) :
    PositiveMultipliers.{u} := by
  intro R _ _ _ _ _ _ a b c pos le
  rw [CommSemiring.mul_comm a, CommSemiring.mul_comm b]
  exact (f pos).mpr le

theorem fromDivision (f : type_of% @Field.IsOrdered.le_mul_inv_iff_mul_le.{u}) :
    PositiveMultipliers.{u} := by
  intro R _ _ _ _ _ _ a b c pos le
  apply (f a (b*c) pos).mp
  have nz : c ≠ 0 := fun eq =>
    ((Std.LawfulOrderLT.lt_iff _ _).mp pos).2 (eq ▸ Std.IsPreorder.le_refl _)
  rwa [Semiring.mul_assoc, Field.mul_inv_cancel nz, Semiring.mul_one]

def NonnegativeProducts : Prop := ∀ {R : Type u} [Ring R] [LE R] [LT R] [IsPartialOrder R]
  [OrderedRing R] [LawfulOrderLT R] {a b : R}, 0 ≤ a → 0 ≤ b → 0 ≤ a*b

theorem fromLeft (f : type_of% @OrderedRing.mul_le_mul_of_nonneg_left.{u}) : NonnegativeProducts.{u} := by
  intro R _ _ _ _ _ _ a b ha hb
  have prod := f hb ha
  rwa [Semiring.mul_zero] at prod

theorem fromRight (f : type_of% @OrderedRing.mul_le_mul_of_nonneg_right.{u}) : NonnegativeProducts.{u} := by
  intro R _ _ _ _ _ _ a b ha hb
  have prod := f ha hb
  rwa [Semiring.zero_mul] at prod

private theorem toNegative {R : Type u} [Ring R] [LE R] [LT R] [IsPartialOrder R] [OrderedRing R]
    {a : R} (h : 0 ≤ a) : -a ≤ 0 := by
  have shift := (OrderedAdd.add_le_left_iff (-a)).mp h
  rwa [AddCommMonoid.zero_add, AddCommGroup.add_neg_cancel] at shift

private theorem eqOfRightSums {R : Type u} [Ring R] {a b t : R} (h : a+t = b+t) : a = b := by
  have eq := congrArg (· + -t) h
  rwa [AddCommMonoid.add_assoc, AddCommMonoid.add_assoc, AddCommGroup.add_neg_cancel,
    AddCommMonoid.add_zero, AddCommMonoid.add_zero] at eq

private theorem doubleNegativeProduct {R : Type u} [Ring R] (a b : R) : (-a)*(-b) = a*b := by
  apply eqOfRightSums (t := (-a)*b)
  rw [← Semiring.left_distrib, AddCommGroup.neg_add_cancel, Semiring.mul_zero,
    ← Semiring.right_distrib, AddCommGroup.add_neg_cancel, Semiring.zero_mul]

theorem fromLeftNeg (f : type_of% @OrderedRing.mul_le_mul_of_nonpos_left.{u}) : NonnegativeProducts.{u} := by
  intro R _ _ _ _ _ _ a b ha hb
  have prod := f (toNegative hb) (toNegative ha)
  rwa [Semiring.mul_zero, doubleNegativeProduct] at prod

theorem fromRightNeg (f : type_of% @OrderedRing.mul_le_mul_of_nonpos_right.{u}) : NonnegativeProducts.{u} := by
  intro R _ _ _ _ _ _ a b ha hb
  have prod := f (toNegative ha) (toNegative hb)
  rwa [Semiring.zero_mul, doubleNegativeProduct] at prod

theorem fromTwoNonpositive (f : type_of% @OrderedRing.mul_nonneg_of_nonpos_of_nonpos.{u}) :
    NonnegativeProducts.{u} := by
  intro R _ _ _ _ _ _ a b ha hb
  have prod := f (toNegative ha) (toNegative hb)
  rwa [doubleNegativeProduct] at prod

private theorem negateLE {R : Type u} [Ring R] [LE R] [LT R] [IsPartialOrder R] [OrderedRing R]
    {a b : R} (le : a ≤ b) : -b ≤ -a := by
  apply (OrderedAdd.add_le_left_iff b).mpr
  rw [AddCommGroup.neg_add_cancel]
  apply (OrderedAdd.add_le_left_iff a).mpr
  rw [AddCommMonoid.zero_add, AddCommMonoid.add_comm (-a) b, AddCommMonoid.add_assoc,
    AddCommGroup.neg_add_cancel, AddCommMonoid.add_zero]
  exact le

private theorem doubleNeg {R : Type u} [Ring R] (a : R) : -(-a) = a := by
  apply eqOfRightSums (t := -a)
  rw [AddCommGroup.neg_add_cancel, AddCommGroup.add_neg_cancel]

private theorem positiveNeg {R : Type u} [Ring R] [LE R] [LT R] [IsPartialOrder R]
    [OrderedRing R] [LawfulOrderLT R] {a : R} (h : 0 < a) : -a < 0 := by
  obtain ⟨ha, na⟩ := (LawfulOrderLT.lt_iff _ _).mp h
  refine (LawfulOrderLT.lt_iff _ _).mpr ⟨toNegative ha, fun contra => na ?_⟩
  have shift := (OrderedAdd.add_le_left_iff a).mp contra
  rwa [AddCommMonoid.zero_add, AddCommGroup.neg_add_cancel] at shift

private theorem mulNegative {R : Type u} [Ring R] (a b : R) : a * (-b) = -(a*b) := by
  apply eqOfRightSums (t := a*b)
  rw [← Semiring.left_distrib, AddCommGroup.neg_add_cancel, Semiring.mul_zero, AddCommGroup.neg_add_cancel]

private theorem nonnegOfNegLE {R : Type u} [Ring R] [LE R] [LT R] [IsPartialOrder R] [OrderedRing R]
    {r : R} (le : -r ≤ 0) : 0 ≤ r := by
  have eq := (OrderedAdd.add_le_left_iff r).mp le
  rwa [AddCommGroup.neg_add_cancel, AddCommMonoid.zero_add] at eq

theorem fromNegRight (f : type_of% @Field.IsOrdered.mul_le_mul_iff_of_neg_right.{u}) :
    PositiveMultipliers.{u} := by
  intro R _ _ _ _ _ _ a b c pos le
  have h := (f (positiveNeg pos)).mpr le
  rw [mulNegative, mulNegative] at h
  have h' := negateLE h
  rwa [doubleNeg, doubleNeg] at h'

theorem fromNegLeft (f : type_of% @Field.IsOrdered.mul_le_mul_iff_of_neg_left.{u}) :
    PositiveMultipliers.{u} := by
  intro R _ _ _ _ _ _ a b c pos le
  have h := (f (positiveNeg pos)).mpr le
  rw [CommSemiring.mul_comm (-c) b, CommSemiring.mul_comm (-c) a, mulNegative, mulNegative] at h
  have h' := negateLE h
  rwa [doubleNeg, doubleNeg] at h'

theorem fromMixedRight (f : type_of% @OrderedRing.mul_nonpos_of_nonneg_of_nonpos.{u}) :
    NonnegativeProducts.{u} := by
  intro R _ _ _ _ _ _ a b ha hb
  have h := f ha (toNegative hb)
  rw [mulNegative] at h
  exact nonnegOfNegLE h

theorem fromMixedLeft (f : type_of% @OrderedRing.mul_nonpos_of_nonpos_of_nonneg.{u}) :
    NonnegativeProducts.{u} := by
  intro R _ _ _ _ _ _ a b ha hb
  have h := f (toNegative ha) hb
  have opposite : (-a)*b = -(a*b) := by
    apply eqOfRightSums (t := a*b)
    rw [← Semiring.right_distrib, AddCommGroup.neg_add_cancel, Semiring.zero_mul, AddCommGroup.neg_add_cancel]
  exact nonnegOfNegLE (opposite ▸ h)

private theorem negativeNonzero {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] {c : R} (neg : c < 0) : c ≠ 0 := by
  rintro rfl
  exact ((Std.LawfulOrderLT.lt_iff _ _).mp neg).2 (Std.IsPreorder.le_refl _)

theorem fromNegativeDivision (f : type_of% @Field.IsOrdered.le_mul_inv_iff_le_mul_of_neg.{u}) :
    PositiveMultipliers.{u} := by
  intro R _ _ _ _ _ _ a b c pos le
  have neg := positiveNeg pos
  have h := (f a (b*(-c)) neg).mp (by
    rwa [Semiring.mul_assoc, Field.mul_inv_cancel (negativeNonzero neg), Semiring.mul_one])
  rw [mulNegative, mulNegative] at h
  have h' := negateLE h
  rwa [doubleNeg, doubleNeg] at h'

theorem fromNegativeDivisionLeft (f : type_of% @Field.IsOrdered.mul_inv_le_iff_mul_le_of_neg.{u}) :
    PositiveMultipliers.{u} := by
  intro R _ _ _ _ _ _ a b c pos le
  have neg := positiveNeg pos
  have h := (f (a*(-c)) b neg).mp (by
    rwa [Semiring.mul_assoc, Field.mul_inv_cancel (negativeNonzero neg), Semiring.mul_one])
  rw [mulNegative, mulNegative] at h
  have h' := negateLE h
  rwa [doubleNeg, doubleNeg] at h'

/-- Opposite weak signs of a nonnegative element and its reciprocal force the reciprocal to vanish. -/
def OppositeSigns : Prop := ∀ {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] {a : R}, 0 ≤ a → a⁻¹ ≤ 0 → a⁻¹ = 0

theorem fromInverseNonneg (f : type_of% @Field.IsOrdered.inv_nonneg_iff.{u}) :
    OppositeSigns.{u} := fun {_} _ _ _ _ _ _ {_} ha h => IsPartialOrder.le_antisymm _ _ h (f.mpr ha)

theorem fromInverseNonpos (f : type_of% @Field.IsOrdered.inv_nonpos_iff.{u}) :
    OppositeSigns.{u} := by
  intro R _ _ _ _ _ _ a ha hi
  have zero : a = 0 := IsPartialOrder.le_antisymm _ _ (f.mp hi) ha
  rw [zero, Field.inv_zero]

/-- Squares of elements with a chosen weak sign are nonnegative even in a partial order. -/
def SignedSquare : Prop := ∀ {R : Type u} [Ring R] [LE R] [LT R] [IsPartialOrder R]
  [OrderedRing R] [LawfulOrderLT R] {a : R}, (0 ≤ a ∨ a ≤ 0) → 0 ≤ a*a

theorem signedSquareOfProduct (f : type_of% @OrderedRing.mul_nonneg.{u}) : SignedSquare.{u} := by
  intro R _ _ _ _ _ _ a sign
  cases sign with
  | inl ha => exact f ha ha
  | inr ha =>
    have h := (OrderedAdd.add_le_left_iff (-a)).mp ha
    rw [AddCommGroup.add_neg_cancel, AddCommMonoid.zero_add] at h
    have pos := f h h
    rwa [doubleNegativeProduct] at pos

def LinearSquare : Prop := ∀ {R : Type u} [Ring R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] (a : R), 0 ≤ a*a

theorem squareOfProductSigns (f : type_of% @OrderedRing.mul_nonneg_iff.{u}) : LinearSquare.{u} := by
  intro R _ _ _ _ _ _ a
  cases IsLinearPreorder.le_total (0 : R) a with
  | inl h => exact f.mpr (.inl ⟨h, h⟩)
  | inr h => exact f.mpr (.inr ⟨h, h⟩)

/-- Every finite sum of squares belongs to the weakly nonnegative cone. -/
def SumOfSquares : Prop := ∀ {R : Type u} [Ring R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] (xs : List R),
    (0 : R) ≤ xs.foldr (fun x total => x^2 + total) (0 : R)

theorem sumsOfSquares (f : type_of% @OrderedRing.sq_nonneg.{u}) : SumOfSquares.{u} := by
  intro R _ _ _ _ _ _ xs
  induction xs with
  | nil => exact IsPreorder.le_refl (0 : R)
  | cons x xs ih =>
    have step := (OrderedAdd.add_le_left_iff (xs.foldr (fun x s => x^2 + s) (0 : R))).mp (f (a := x))
    rw [AddCommMonoid.zero_add] at step
    exact IsPreorder.le_trans _ _ _ ih step

def witnesses : List (Name × (Name × Name)) := [
  (``Field.IsOrdered.mul_le_mul_iff_of_pos_left, ``PositiveMultipliers, ``fromPosLeft),
  (``Field.IsOrdered.mul_le_mul_iff_of_pos_right, ``PositiveMultipliers, ``fromPosRight),
  (``Field.IsOrdered.mul_le_mul_iff_of_neg_left, ``PositiveMultipliers, ``fromNegLeft),
  (``Field.IsOrdered.mul_le_mul_iff_of_neg_right, ``PositiveMultipliers, ``fromNegRight),
  (``Field.IsOrdered.le_mul_inv_iff_mul_le, ``PositiveMultipliers, ``fromDivision),
  (``Field.IsOrdered.le_mul_inv_iff_le_mul_of_neg, ``PositiveMultipliers, ``fromNegativeDivision),
  (``Field.IsOrdered.mul_inv_le_iff_mul_le_of_neg, ``PositiveMultipliers, ``fromNegativeDivisionLeft),
  (``Field.IsOrdered.inv_nonpos_iff, ``OppositeSigns, ``fromInverseNonpos),
  (``Field.IsOrdered.inv_nonneg_iff, ``OppositeSigns, ``fromInverseNonneg),
  (``OrderedRing.mul_le_mul_of_nonneg_left, ``NonnegativeProducts, ``fromLeft),
  (``OrderedRing.mul_le_mul_of_nonneg_right, ``NonnegativeProducts, ``fromRight),
  (``OrderedRing.mul_le_mul_of_nonpos_left, ``NonnegativeProducts, ``fromLeftNeg),
  (``OrderedRing.mul_le_mul_of_nonpos_right, ``NonnegativeProducts, ``fromRightNeg),
  (``OrderedRing.mul_nonneg_of_nonpos_of_nonpos, ``NonnegativeProducts, ``fromTwoNonpositive),
  (``OrderedRing.mul_nonpos_of_nonneg_of_nonpos, ``NonnegativeProducts, ``fromMixedRight),
  (``OrderedRing.mul_nonpos_of_nonpos_of_nonneg, ``NonnegativeProducts, ``fromMixedLeft),
  (``OrderedRing.mul_nonneg, ``SignedSquare, ``signedSquareOfProduct),
  (``OrderedRing.mul_nonneg_iff, ``LinearSquare, ``squareOfProductSigns),
  (``OrderedRing.sq_nonneg, ``SumOfSquares, ``sumsOfSquares)]

private theorem notLTOfDoubleNegLE {α : Type u} [LE α] [LT α] [LawfulOrderLT α]
    {a b : α} (h : ¬¬ b ≤ a) : ¬ a < b :=
  fun lt => h ((LawfulOrderLT.lt_iff _ _).mp lt).2

private theorem doubleNegLE {α : Type u} [LE α] [LT α] [LawfulOrderLT α] [IsLinearPreorder α]
    {a b : α} (h : ¬ a < b) : ¬¬ b ≤ a := by
  intro no
  rcases IsLinearPreorder.le_total a b with le | le
  · exact h ((LawfulOrderLT.lt_iff _ _).mpr ⟨le, no⟩)
  · exact no le

/-- Double-negation stability of comparison in a linearly preordered ring. -/
def StableRingLE : Prop := ∀ {α : Type u} [LE α] [LT α] [LawfulOrderLT α] [IsLinearPreorder α]
  [Ring α] [OrderedRing α] (a b : α), ¬¬ a ≤ b → a ≤ b

attribute [local instance] Ring.intCast Semiring.natCast

theorem offsetRule : (type_of% @Grind.Order.le_of_not_lt_k.{u}) ↔ StableRingLE.{u} := by
  constructor
  · intro rule α _ _ _ _ _ _ a b h
    have shift (z : α) : z + ((0 : Int) : α) = z :=
      (congrArg (z + ·) Ring.intCast_zero).trans (Semiring.add_zero z)
    have order := rule (a := b) (b := a) (k := 0) (k' := 0) rfl
    rw [shift, shift] at order
    exact order (notLTOfDoubleNegLE h)
  · intro stable α _ _ _ _ _ _ a b k k' cert denied
    have same : k' = -k := eq_of_beq ((Int.beq'_eq_beq _ _).symm ▸ cert)
    subst k'
    have h := OrderedAdd.add_le_left (stable _ _ (doubleNegLE denied)) (- (k : α))
    rwa [Semiring.add_assoc, AddCommGroup.add_neg_cancel, Semiring.add_zero, ← Ring.intCast_neg] at h

/-- Double-negation stability of the nonpositive cone in a linearly ordered integer module. -/
def StableModuleCone : Prop := ∀ {α : Type u} [IntModule α] [LE α] [LT α] [LawfulOrderLT α]
  [IsLinearOrder α] [OrderedAdd α] (a : α), ¬¬ a ≤ 0 → a ≤ 0

theorem linearRule : (type_of% @Linarith.not_lt_norm.{u}) ↔ StableModuleCone.{u} := by
  constructor
  · intro rule α _ _ _ _ _ _ a h
    exact rule (.leaf a) .zero (.var 0) (.add 1 0 .nil) rfl (notLTOfDoubleNegLE h)
  · intro stable α _ _ _ _ _ _ ctx lhs rhs p cert denied
    apply stable
    exact fun no => doubleNegLE denied (fun le => no (Linarith.le_norm ctx rhs lhs p cert le))

/-- Double-negation stability of the nonpositive cone in a linearly ordered commutative ring. -/
def StableCommRingCone : Prop := ∀ {α : Type u} [CommRing α] [LE α] [LT α] [LawfulOrderLT α]
  [IsLinearOrder α] [OrderedRing α] (a : α), ¬¬ a ≤ 0 → a ≤ 0

theorem commRingRule : (type_of% @CommRing.not_lt_norm.{u}) ↔ StableCommRingCone.{u} := by
  constructor
  · intro rule α _ _ _ _ _ _ a h
    have result := rule (.leaf a) (.num 0) (.var 0) (CommRing.Poly.ofVar 0) rfl (notLTOfDoubleNegLE h)
    rw [CommRing.Poly.denote_ofVar] at result
    exact result
  · intro stable α _ _ _ _ _ _ ctx lhs rhs p cert denied
    apply stable
    exact fun no => doubleNegLE denied (fun le => no (CommRing.le_norm ctx rhs lhs p cert le))

def stabilityEquivalences : List (Name × Name × Name) := [
  (``Grind.Order.le_of_not_lt_k, ``StableRingLE, ``offsetRule),
  (``Linarith.not_lt_norm, ``StableModuleCone, ``linearRule),
  (``CommRing.not_lt_norm, ``StableCommRingCone, ``commRingRule)]

end WeakRingOrder

namespace NaturalCancellation

open Nat.Internal.Linear

/-- Two slots in the official linear expression evaluator. -/
private abbrev pairCtx (a b : Nat) : Context := .branch 1 (.leaf a) (.leaf b)
private abbrev plusOne (i : Nat) : Nat.Internal.Linear.Expr := .add (.var i) (.num 1)

/-- Removing one successor from each side preserves the proposition itself. -/
def SuccLeEq := ∀ a b : Nat, (a.succ ≤ b.succ) = (a ≤ b)

theorem exprEq (rule : type_of% @Expr.of_cancel_eq) : type_of% @Nat.succ.injEq := by
  intro a b
  exact rule (pairCtx a b) (plusOne 0) (plusOne 1) (.var 0) (.var 1) rfl

theorem exprLe (rule : type_of% @Expr.of_cancel_le) : SuccLeEq := by
  intro a b
  exact rule (pairCtx a b) (plusOne 0) (plusOne 1) (.var 0) (.var 1) rfl

theorem exprNormEq (rule : type_of% @ExprCnstr.eq_of_toNormPoly_eq) : type_of% @Nat.succ.injEq := by
  intro a b
  exact rule (pairCtx a b) ⟨true, plusOne 0, plusOne 1⟩ ⟨true, .var 0, .var 1⟩ rfl

theorem exprNorm (rule : type_of% @ExprCnstr.denote_toNormPoly) : type_of% @Nat.succ.injEq := by
  intro a b
  have h := (rule (pairCtx a b) ⟨true, plusOne 0, plusOne 1⟩).symm
  change (a.succ = b.succ) = (1 * a = 1 * b) at h
  rwa [Nat.one_mul, Nat.one_mul] at h

private abbrev polyPlus (i : Nat) : Poly := [(1, i), (1, fixedVar)]

theorem polyEq (rule : type_of% @Poly.denote_eq_cancel_eq) : type_of% @Nat.succ.injEq := by
  intro a b
  have h := (rule (pairCtx a b) (polyPlus 0) (polyPlus 1)).symm
  change ((1 * a) + 1 = (1 * b) + 1) = (1 * a = 1 * b) at h
  rwa [Nat.one_mul, Nat.one_mul] at h

theorem polyLe (rule : type_of% @Poly.denote_le_cancel_eq) : SuccLeEq := by
  intro a b
  have h := (rule (pairCtx a b) (polyPlus 0) (polyPlus 1)).symm
  change ((1 * a) + 1 ≤ (1 * b) + 1) = (1 * a ≤ 1 * b) at h
  rwa [Nat.one_mul, Nat.one_mul] at h


/-- Strict comparison reflects the same successor cancellation. -/
def SuccLtEq := ∀ a b : Nat, (a.succ < b.succ) = (a < b)

theorem exprLt (rule : type_of% @Expr.of_cancel_lt) : SuccLtEq := by
  intro a b
  exact rule (pairCtx a b) (plusOne 0) (plusOne 1) (.var 0) (.var 1) rfl

end NaturalCancellation

namespace NaturalCertificates

open Nat.Internal.Linear

/- The pinned `Poly.isZero` uses a general bitwise operation in its wildcard matcher.
Only its two list-constructor equations enter these proofs. -/
variable (zeroTest : Poly → Bool) (nilTest : zeroTest [] = true)
  (consTest : ∀ head tail, zeroTest (head :: tail) = false)

abbrev valid (c : PolyCnstr) :=
  bif c.eq then zeroTest c.lhs && zeroTest c.rhs else zeroTest c.lhs

abbrev unsat (c : PolyCnstr) :=
  bif c.eq then (zeroTest c.lhs && c.rhs.isNonZero) || (c.lhs.isNonZero && zeroTest c.rhs)
  else c.lhs.isNonZero && zeroTest c.rhs

abbrev ValidRule := ∀ (ctx : Context) {c : PolyCnstr}, valid zeroTest c = true → c.denote ctx = True
abbrev UnsatRule := ∀ (ctx : Context) {c : PolyCnstr}, unsat zeroTest c = true → c.denote ctx = False

/-- The empty polynomial compares with zero and with every nonnegative value. -/
def ZeroTrue := ((0 : Nat) = 0) = True ∧ ∀ n : Nat, (0 ≤ n) = True

/-- A positive polynomial can occur on either side of equality, or below zero. -/
def PositiveFalse := ∀ n : Nat,
  ((0 = n.succ) = False) ∧ ((n.succ = 0) = False) ∧ ((n.succ ≤ 0) = False)

private theorem andParts (a b : Bool) (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

private theorem orParts (a b : Bool) (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> first | exact .inl rfl | exact .inr rfl | contradiction

include consTest in
private theorem zeroValue (ctx : Context) (p : Poly) (h : zeroTest p = true) : p.denote ctx = 0 := by
  cases p with
  | nil => rfl
  | cons term tail => exact Bool.noConfusion ((consTest term tail).symm.trans h)

private theorem positiveValue (ctx : Context) (p : Poly) (h : p.isNonZero = true) : 0 < p.denote ctx := by
  induction p with
  | nil => contradiction
  | cons term tail ih =>
    obtain ⟨k, v⟩ := term
    change (bif v == fixedVar then decide (k > 0) else Poly.isNonZero tail) = true at h
    change 0 < k * Var.denote ctx v + Poly.denote ctx tail
    cases fixed : (v == fixedVar) with
    | true =>
      rw [fixed] at h
      have val : Var.denote ctx v = 1 := congrArg (Bool.rec (motive := fun _ => Nat) (ctx.get v) 1) fixed
      rw [val, Nat.mul_one]
      exact Nat.lt_of_lt_of_le (of_decide_eq_true h) (Nat.le_add_right ..)
    | false =>
      rw [fixed] at h
      exact Nat.lt_of_lt_of_le (ih h) (Nat.le_add_left ..)

private abbrev literal (n : Nat) : Poly := [(n, fixedVar)]
private theorem literalValue (n : Nat) : (literal n).denote (.leaf 0) = n := Nat.mul_one n

include nilTest consTest in
theorem validCertificateIff : ValidRule zeroTest ↔ ZeroTrue := by
  constructor
  · intro rule
    refine ⟨rule (.leaf 0) (c := ⟨true, [], []⟩) (by
      change (zeroTest [] && zeroTest []) = true
      rw [nilTest]
      rfl), fun n => ?_⟩
    have result := rule (.leaf 0) (c := ⟨false, [], literal n⟩) nilTest
    change (0 ≤ (literal n).denote (.leaf 0)) = True at result
    rwa [literalValue] at result
  · intro tags ctx c cert
    obtain ⟨kind, l, r⟩ := c
    cases kind with
    | false =>
      change (l.denote ctx ≤ r.denote ctx) = True
      rw [zeroValue zeroTest consTest ctx l cert]
      exact tags.2 _
    | true =>
      have both := andParts (zeroTest l) (zeroTest r) cert
      change (l.denote ctx = r.denote ctx) = True
      rw [zeroValue zeroTest consTest ctx l both.1, zeroValue zeroTest consTest ctx r both.2]
      exact tags.1

include nilTest consTest in
theorem unsatCertificateIff : UnsatRule zeroTest ↔ PositiveFalse := by
  constructor
  · intro rule n
    have pos : (literal n.succ).isNonZero = true := decide_eq_true (Nat.zero_lt_succ n)
    have left := rule (.leaf 0) (c := ⟨true, [], literal n.succ⟩) (by
      change (zeroTest [] && (literal n.succ).isNonZero || false && zeroTest (literal n.succ)) = true
      rw [nilTest, pos]
      rfl)
    have right := rule (.leaf 0) (c := ⟨true, literal n.succ, []⟩) (by
      change (zeroTest (literal n.succ) && false || (literal n.succ).isNonZero && zeroTest []) = true
      rw [nilTest, consTest, pos]
      rfl)
    have order := rule (.leaf 0) (c := ⟨false, literal n.succ, []⟩) (by
      change ((literal n.succ).isNonZero && zeroTest []) = true
      rw [nilTest, pos]
      rfl)
    change (0 = (literal n.succ).denote (.leaf 0)) = False at left
    change ((literal n.succ).denote (.leaf 0) = 0) = False at right
    change ((literal n.succ).denote (.leaf 0) ≤ 0) = False at order
    rw [literalValue] at left right order
    exact ⟨left, right, order⟩
  · intro tags ctx c cert
    obtain ⟨kind, l, r⟩ := c
    have positive (p : Poly) (h : p.isNonZero = true) : ∃ n : Nat, p.denote ctx = n.succ := by
      have pos := positiveValue ctx p h
      cases e : p.denote ctx with
      | zero => exact (Nat.ne_zero_of_lt pos e).elim
      | succ n => exact ⟨n, rfl⟩
    cases kind with
    | false =>
      have both := andParts l.isNonZero (zeroTest r) cert
      obtain ⟨n, e⟩ := positive l both.1
      change (l.denote ctx ≤ r.denote ctx) = False
      rw [e, zeroValue zeroTest consTest ctx r both.2]
      exact (tags n).2.2
    | true =>
      change (l.denote ctx = r.denote ctx) = False
      cases orParts _ _ cert with
      | inl both =>
        have parts := andParts (zeroTest l) r.isNonZero both
        obtain ⟨n, e⟩ := positive r parts.2
        rw [zeroValue zeroTest consTest ctx l parts.1, e]
        exact (tags n).1
      | inr both =>
        have parts := andParts l.isNonZero (zeroTest r) both
        obtain ⟨n, e⟩ := positive l parts.1
        rw [e, zeroValue zeroTest consTest ctx r parts.2]
        exact (tags n).2.1

/-- Ordinary official imports reduce the empty test on both list constructors. -/
theorem validIff : (type_of% @PolyCnstr.eq_true_of_isValid) ↔ ZeroTrue :=
  validCertificateIff Poly.isZero rfl (fun _ _ => rfl)

theorem unsatIff : (type_of% @PolyCnstr.eq_false_of_isUnsat) ↔ PositiveFalse :=
  unsatCertificateIff Poly.isZero rfl (fun _ _ => rfl)

/-- Cancelling identical variables produces a zero polynomial on both sides. -/
def ReflexiveTrue := ∀ n : Nat, ((n = n) = True) ∧ ((n ≤ n) = True)

/-- Cancelling a variable from its successor leaves the constant one. -/
def SuccessorFalse := ∀ n : Nat,
  ((n.succ = n) = False) ∧ ((n = n.succ) = False) ∧ ((n.succ ≤ n) = False)

include nilTest in
theorem exprValid (rule : ∀ (ctx : Context) (c : ExprCnstr),
    valid zeroTest c.toNormPoly = true → c.denote ctx = True) : ReflexiveTrue := by
  intro n
  have both : (zeroTest [] && zeroTest []) = true := by rw [nilTest]; rfl
  exact ⟨rule (.leaf n) ⟨true, .var 0, .var 0⟩ both,
    rule (.leaf n) ⟨false, .var 0, .var 0⟩ nilTest⟩

include nilTest consTest in
theorem exprUnsat (rule : ∀ (ctx : Context) (c : ExprCnstr),
    unsat zeroTest c.toNormPoly = true → c.denote ctx = False) : SuccessorFalse := by
  intro n
  let x : Nat.Internal.Linear.Expr := .var 0
  let succ : Nat.Internal.Linear.Expr := .add x (.num 1)
  have positiveLeft : (zeroTest [(1, fixedVar)] && false || true && zeroTest []) = true := by
    rw [nilTest, consTest]
    rfl
  have positiveRight : (zeroTest [] && true || false && zeroTest [(1, fixedVar)]) = true := by
    rw [nilTest]
    rfl
  have order : (true && zeroTest []) = true := by rw [nilTest]; rfl
  exact ⟨rule (.leaf n) ⟨true, succ, x⟩ positiveLeft,
    rule (.leaf n) ⟨true, x, succ⟩ positiveRight, rule (.leaf n) ⟨false, succ, x⟩ order⟩

theorem ofExprValid : (type_of% @ExprCnstr.eq_true_of_isValid) → ReflexiveTrue :=
  exprValid Poly.isZero rfl

theorem ofExprUnsat : (type_of% @ExprCnstr.eq_false_of_isUnsat) → SuccessorFalse :=
  exprUnsat Poly.isZero rfl (fun _ _ => rfl)

end NaturalCertificates

namespace IntegerCancellation

open Int.Internal.Linear

private abbrev pairCtx (a b : Int) : Context := .branch 1 (.leaf a) (.leaf b)
private abbrev plusOne (i : Nat) : Int.Internal.Linear.Expr := .add (.var i) (.num 1)
def AddOneEq := ∀ a b : Int, (a + 1 = b + 1) = (a = b)
def AddOneLE := ∀ a b : Int, (a + 1 ≤ b + 1) = (a ≤ b)
private abbrev difference : Poly := .add (-1) 1 (.add 1 0 (.num 0))

/-- Subtracting the right argument from both sides preserves the equality proposition. -/
def EqualityDifference := ∀ a b : Int, (a = b) = (a - b = 0)

/-- Subtracting the right argument from both sides preserves the order proposition. -/
def OrderDifference := ∀ a b : Int, (a ≤ b) = (a - b ≤ 0)

/-- Inline the checked comparison proof so that empty-kernel replay needs only pinned Init. -/
private theorem reflectedComparison : type_of% @OmegaChecks.InitCompiler.ProofRules.polyBEq := by
  run_tac
    let .thmInfo proof ← getConstInfo ``OmegaChecks.InitCompiler.ProofRules.polyBEq
      | throwError "missing polynomial comparison proof"
    let env ← getEnv
    let owner := env.getModuleIdxFor? proof.name
    let body ← Meta.deltaExpand proof.value (fun n => env.getModuleIdxFor? n == owner) (allowOpaque := true)
    (← Elab.Tactic.getMainGoal).assign body

private theorem certified (c : Context) (a b : Int.Internal.Linear.Expr) (p : Poly) (h : norm_eq_cert a b p) :
    p.denote' c = a.denote c - b.denote c := by
  have same := (reflectedComparison p (a.sub b).norm).mp h
  rw [same, Poly.denote'_eq_denote, Expr.denote_norm]
  rfl

theorem eqNormIff : (type_of% @norm_eq) ↔ EqualityDifference := by
  constructor
  · intro normalize a b
    have value := certified (pairCtx a b) (.var 0) (.var 1) difference rfl
    exact (normalize (pairCtx a b) (.var 0) (.var 1) difference rfl).trans (congrArg (· = 0) value)
  · intro law c a b p h
    exact (law _ _).trans (congrArg (· = 0) (certified c a b p h).symm)

theorem leNormIff : (type_of% @norm_le) ↔ OrderDifference := by
  constructor
  · intro normalize a b
    have value := certified (pairCtx a b) (.var 0) (.var 1) difference rfl
    exact (normalize (pairCtx a b) (.var 0) (.var 1) difference rfl).trans (congrArg (· ≤ 0) value)
  · intro law c a b p h
    exact (law _ _).trans (congrArg (· ≤ 0) (certified c a b p h).symm)

theorem eqVarIff : (type_of% @norm_eq_var) ↔ EqualityDifference := by
  constructor
  · intro normalize a b
    exact (normalize (pairCtx b a) (.sub (.var 1) (.var 0)) (.num 0) 1 0 rfl).symm
  · intro law c l r x y h
    have same := (reflectedComparison _ _).mp h
    have value := congrArg (Poly.denote c) same
    rw [Expr.denote_norm] at value
    change l.denote c - r.denote c = 1 * x.denote c + ((-1) * y.denote c + 0) at value
    rw [Int.one_mul, Int.neg_one_mul, Int.add_zero] at value
    exact (law _ _).trans ((congrArg (· = 0) value).trans (law _ _).symm)

theorem eqVar (rule : type_of% @norm_eq_var) : AddOneEq := by
  intro a b
  exact rule (pairCtx b a) (plusOne 1) (plusOne 0) 1 0 rfl

theorem eqNorm (rule : type_of% @norm_eq) : AddOneEq := by
  intro a b
  exact (rule (pairCtx a b) (plusOne 0) (plusOne 1) difference rfl).trans
    (rule (pairCtx a b) (.var 0) (.var 1) difference rfl).symm

theorem leNorm (rule : type_of% @norm_le) : AddOneLE := by
  intro a b
  exact (rule (pairCtx a b) (plusOne 0) (plusOne 1) difference rfl).trans
    (rule (pairCtx a b) (.var 0) (.var 1) difference rfl).symm

theorem eqCoeff (rule : type_of% @norm_eq_coeff) : AddOneEq := by
  intro a b
  exact (rule (pairCtx a b) (plusOne 0) (plusOne 1) difference 1 rfl).trans
    (rule (pairCtx a b) (.var 0) (.var 1) difference 1 rfl).symm

theorem leCoeff (rule : type_of% @norm_le_coeff) : AddOneLE := by
  intro a b
  exact (rule (pairCtx a b) (plusOne 0) (plusOne 1) difference 1 rfl).trans
    (rule (pairCtx a b) (.var 0) (.var 1) difference 1 rfl).symm

/-- Cancelling a common factor in a divisibility proposition preserves that proposition's identity. -/
def DoubledDivisibility := ∀ x : Int, ((2 : Int) ∣ 2 * x) = ((1 : Int) ∣ x)

theorem doubledDivisibility (rule : type_of% @norm_dvd_gcd) : DoubledDivisibility :=
  fun x => rule (.leaf x) 2 (.mulL 2 (.var 0)) 1 (.add 1 0 (.num 0)) 2 rfl

/-- The normalization rule identifies each impossible successor equality with falsity. -/
def SuccessorFalse := ∀ z : Int, (z = z + 1) = False

theorem successorFalse (rule : type_of% @eq_eq_false) : SuccessorFalse :=
  fun z => rule (.leaf z) (.var 0) (.add (.var 0) (.num 1)) rfl

def ZeroOneFalse := ((0 : Int) = 1) = False

theorem zeroOneFalse (rule : type_of% @eq_eq_false_of_divCoeff) : ZeroOneFalse :=
  rule (.leaf 0) (.num 0) (.num 1) 2 rfl

def TwoDividesOneFalse := ((2 : Int) ∣ 1) = False

theorem twoDividesOneFalse (rule : type_of% @dvd_eq_false) : TwoDividesOneFalse :=
  rule (.leaf 0) 2 (.num 1) rfl

def AddOneEqOne := ∀ a : Int, (a + 1 = 1) = (a = 0)

theorem addOneEqOne (rule : type_of% @norm_eq_var_const) : AddOneEqOne :=
  fun a => rule (.leaf a) (.add (.var 0) (.num 1)) (.num 1) 0 0 rfl

/-- Normalizing a variable against itself leaves the constant zero. -/
def ReflexiveEq := ∀ z : Int, (z = z) = True

def ReflexiveLE := ∀ z : Int, (z ≤ z) = True

/-- Normalizing a successor against the original variable leaves the constant one. -/
def SuccessorLEFalse := ∀ z : Int, (z + 1 ≤ z) = False

theorem reflexiveEqOfTest (test : Poly → Bool) (zero : test (.num 0) = true)
    (rule : ∀ (ctx : Context) (lhs rhs : Int.Internal.Linear.Expr),
      test (lhs.sub rhs).norm = true → (lhs.denote ctx = rhs.denote ctx) = True) : ReflexiveEq :=
  fun z => rule (.leaf z) (.var 0) (.var 0) zero

theorem reflexiveLEOfTest (test : Poly → Bool) (zero : test (.num 0) = true)
    (rule : ∀ (ctx : Context) (lhs rhs : Int.Internal.Linear.Expr),
      test (lhs.sub rhs).norm = true → (lhs.denote ctx ≤ rhs.denote ctx) = True) : ReflexiveLE :=
  fun z => rule (.leaf z) (.var 0) (.var 0) zero

theorem successorLEOfTest (test : Poly → Bool) (one : test (.num 1) = true)
    (rule : ∀ (ctx : Context) (lhs rhs : Int.Internal.Linear.Expr),
      test (lhs.sub rhs).norm = true → (lhs.denote ctx ≤ rhs.denote ctx) = False) : SuccessorLEFalse :=
  fun z => rule (.leaf z) (plusOne 0) (.var 0) one

theorem ofValidEq : (type_of% @eq_eq_true) → ReflexiveEq :=
  reflexiveEqOfTest Poly.isValidEq rfl

theorem ofValidLE : (type_of% @le_eq_true) → ReflexiveLE :=
  reflexiveLEOfTest Poly.isValidLe rfl

theorem ofUnsatLE : (type_of% @le_eq_false) → SuccessorLEFalse :=
  successorLEOfTest Poly.isUnsatLe rfl

private theorem numeralTerms (k a z : Int) :
    Expr.toPoly'.go k (.num a) (.num z) = .num (k * a + z) := by
  letI : BEq Int := @instBEqOfDecidableEq Int Int.instDecidableEq
  unfold Expr.toPoly'.go
  cases test : a == 0 with
  | true =>
    have h : a = 0 := @LawfulBEq.eq_of_beq Int _ Int.instLawfulBEq _ _ test
    subst a
    rw [Int.mul_zero, Int.zero_add]
    rfl
  | false => rfl

private theorem literalDifference (a b : Int) :
    (Expr.sub (.num a) (.num b)).norm = .num (a - b) := by
  change (Expr.toPoly'.go 1 (.num a) (Expr.toPoly'.go (-1) (.num b) (.num 0))).norm = _
  rw [numeralTerms, numeralTerms, Int.one_mul, Int.neg_one_mul, Int.add_zero]
  rfl

theorem eqVarConstIff : (type_of% @norm_eq_var_const) ↔ EqualityDifference := by
  constructor
  · intro rule a b
    apply Eq.symm
    apply rule (.leaf a) (.sub (.var 0) (.num b)) (.num 0) 0 b
    apply (reflectedComparison _ _).mpr
    change (Expr.toPoly'.go 1 (.var 0) (Expr.toPoly'.go (-1) (.num b) (.num 0))).norm = _
    rw [numeralTerms, Int.neg_one_mul, Int.add_zero]
    rfl
  · intro law c l r x k cert
    have same := (reflectedComparison _ _).mp cert
    have value := congrArg (Poly.denote c) same
    rw [Expr.denote_norm] at value
    change l.denote c - r.denote c = 1 * x.denote c + -k at value
    rw [Int.one_mul] at value
    exact (law _ _).trans ((congrArg (· = 0) value).trans (law _ _).symm)

def NegativeEquality := ∀ a b : Int, a ≠ b → (a = b) = False
def PositiveOrder := ∀ a b : Int, a ≤ b → (a ≤ b) = True
def NegativeOrder := ∀ a b : Int, ¬ a ≤ b → (a ≤ b) = False

private theorem normalizedAt (c : Context) (l r : Int.Internal.Linear.Expr) {z : Int} (hp : (l.sub r).norm = .num z) :
    l.denote c - r.denote c = z :=
  (Expr.denote_norm c (l.sub r)).symm.trans (congrArg (Poly.denote c) hp)

theorem posEqIff : (type_of% @eq_eq_true) ↔ ReflexiveEq := by
  constructor
  · exact ofValidEq
  · intro law c l r cert
    cases hp : (l.sub r).norm with
    | num z =>
      rw [hp] at cert
      have h : z = 0 := beq_iff_eq.mp cert
      have eq := Int.sub_eq_zero.mp ((normalizedAt c l r hp).trans h)
      exact (congrArg (fun x : Int => l.denote c = x) eq.symm).trans (law _)
    | add k x p => rw [hp] at cert; exact nomatch cert

theorem negEqIff : (type_of% @eq_eq_false) ↔ NegativeEquality := by
  constructor
  · intro rule a b ne
    apply rule (.leaf 0) (.num a) (.num b)
    rw [literalDifference]
    change (!(a - b).beq' 0) = true
    cases test : (a - b).beq' 0 with
    | false => rfl
    | true =>
      have same := (reflectedComparison (.num (a - b)) (.num 0)).mp test
      exact False.elim (ne (Int.sub_eq_zero.mp (Poly.num.inj same)))
  · intro law c l r cert
    apply law
    cases hp : (l.sub r).norm with
    | num z =>
      rw [hp] at cert
      change (!(z.beq' 0)) = true at cert
      have ne : z ≠ 0 := fun same => by
        have hit : z.beq' 0 = true :=
          (reflectedComparison (.num z) (.num 0)).mpr (congrArg Poly.num same)
        rw [hit] at cert
        exact Bool.noConfusion cert
      exact fun eq => ne ((normalizedAt c l r hp).symm.trans (Int.sub_eq_zero.mpr eq))
    | add k x p => rw [hp] at cert; exact nomatch cert

theorem posLeIff : (type_of% @le_eq_true) ↔ PositiveOrder := by
  constructor
  · intro rule a b le
    apply rule (.leaf 0) (.num a) (.num b)
    rw [literalDifference]
    exact decide_eq_true (Int.sub_nonpos_of_le le)
  · intro law c l r cert
    apply law
    cases hp : (l.sub r).norm with
    | num z =>
      rw [hp] at cert
      apply Int.le_of_sub_nonpos
      rw [normalizedAt c l r hp]
      exact of_decide_eq_true cert
    | add k x p => rw [hp] at cert; exact nomatch cert

theorem negLeIff : (type_of% @le_eq_false) ↔ NegativeOrder := by
  constructor
  · intro rule a b neg
    apply rule (.leaf 0) (.num a) (.num b)
    rw [literalDifference]
    exact decide_eq_true (Int.sub_pos_of_lt (Int.not_le.mp neg))
  · intro law c l r cert
    apply law
    cases hp : (l.sub r).norm with
    | num z =>
      rw [hp] at cert
      have positive : 0 < z := of_decide_eq_true cert
      exact fun le => (Int.not_le_of_gt positive) ((normalizedAt c l r hp) ▸ (Int.sub_nonpos_of_le le))
    | add k x p => rw [hp] at cert; exact nomatch cert

/-- Tightening an odd bound divides by two and rounds its constant upward. -/
def OddBound := ∀ a : Int, (2 * a + 1 ≤ 0) = (a + 1 ≤ 0)

theorem oddBound (rule : type_of% @norm_le_coeff_tight) : OddBound :=
  fun a => rule (.leaf a) (.add (.mulL 2 (.var 0)) (.num 1)) (.num 0) (.add 1 0 (.num 1)) 2 rfl

def LiteralReflection := ∀ a b : Int, (a.beq' b = true) = (Poly.num a = Poly.num b)

theorem literalReflection (rule : type_of% @Poly.beq'_eq) : LiteralReflection :=
  fun a b => rule (.num a) (.num b)

/-- Equal and unequal polynomial pairs have the two canonical Boolean equality types. -/
def PolynomialEqualityForms :=
  (∀ p : Poly, (p = p) = (true = true)) ∧
  (∀ p q : Poly, p ≠ q → (p = q) = (false = true))

theorem polynomialEqualityIff : (type_of% @Poly.beq'_eq) ↔ PolynomialEqualityForms := by
  constructor
  · intro rule
    constructor
    · intro p
      have yes := (reflectedComparison p p).mpr rfl
      exact (rule p p).symm.trans (congrArg (· = true) yes)
    · intro p q ne
      cases test : p.beq' q with
      | false => exact (rule p q).symm.trans (congrArg (· = true) test)
      | true => exact (ne ((reflectedComparison p q).mp test)).elim
  · intro forms p q
    cases test : p.beq' q with
    | false =>
      apply (forms.2 p q _).symm
      exact fun eq => Bool.noConfusion (test.symm.trans ((reflectedComparison p q).mpr eq))
    | true =>
      have eq := (reflectedComparison p q).mp test
      cases eq
      exact (forms.1 p).symm

/-- Positive scaling preserves the identity of these proposition types as well as their truth. -/
def DoubledOrder := ∀ x : Int, (2 * x ≤ 0) = (x ≤ 0)
def DoubledEquality := ∀ x : Int, (2 * x = 0) = (x = 0)

theorem doubledOrder (rule : type_of% @norm_le_coeff) : DoubledOrder :=
  fun x => rule (.leaf x) (.mulL 2 (.var 0)) (.num 0) (.add 1 0 (.num 0)) 2 rfl

theorem doubledOrderTight (rule : type_of% @norm_le_coeff_tight) : DoubledOrder :=
  fun x => rule (.leaf x) (.mulL 2 (.var 0)) (.num 0) (.add 1 0 (.num 0)) 2 rfl

theorem doubledEquality (rule : type_of% @norm_eq_coeff) : DoubledEquality :=
  fun x => rule (.leaf x) (.mulL 2 (.var 0)) (.num 0) (.add 1 0 (.num 0)) 2 rfl

/-- Complementing a nonnegative sign yields the proposition for the matching negative successor. -/
def NegativeSuccessorSign := ∀ n : Nat, (¬ Int.NonNeg (.ofNat n)) = Int.NonNeg (.negSucc n)
def NaturalSign := ∀ n : Nat, (¬ Int.NonNeg (.negSucc n)) = Int.NonNeg (.ofNat n)

theorem signOfNotLE (rule : type_of% @Int.not_le_eq) : NegativeSuccessorSign :=
  fun n => rule 0 (.ofNat n)

theorem signOfNotGE (rule : type_of% @Int.not_ge_eq) : NegativeSuccessorSign :=
  signOfNotLE fun a b => rule b a

theorem signOfNotLT (rule : type_of% @Int.not_lt_eq) : NaturalSign :=
  fun n => rule (.ofNat n) 0

theorem signOfNotGT (rule : type_of% @Int.not_gt_eq) : NaturalSign :=
  signOfNotLT fun a b => rule b a

theorem reverseNonStrict : (type_of% @Int.not_ge_eq) ↔ (type_of% @Int.not_le_eq) :=
  ⟨fun rule a b => rule b a, fun rule a b => rule b a⟩

theorem reverseStrict : (type_of% @Int.not_gt_eq) ↔ (type_of% @Int.not_lt_eq) :=
  ⟨fun rule a b => rule b a, fun rule a b => rule b a⟩

def ComplementedSigns := NegativeSuccessorSign ∧ NaturalSign

theorem notStrictIffNotWeak : (type_of% @Int.not_lt_eq) ↔ (type_of% @Int.not_le_eq) := by
  constructor
  · intro rule a b
    have eq := rule (a - 1) b
    change (¬ a - 1 + 1 ≤ b) = Int.NonNeg (a - 1 - b) at eq
    change (¬ a ≤ b) = Int.NonNeg (a - (b + 1))
    rw [Int.sub_add_cancel, Int.sub_sub, Int.add_comm 1 b] at eq
    exact eq
  · intro rule a b
    have eq := rule (a + 1) b
    change (¬ (a + 1) ≤ b) = Int.NonNeg ((a + 1) - (b + 1)) at eq
    rw [Int.add_sub_add_right] at eq
    exact eq

private theorem signsOfWeak (rule : type_of% @Int.not_le_eq) : ComplementedSigns :=
  ⟨signOfNotLE rule, signOfNotLT (notStrictIffNotWeak.mpr rule)⟩

private theorem complement (signs : ComplementedSigns) (d : Int) :
    (¬ Int.NonNeg d) = Int.NonNeg (-(d + 1)) := by
  cases d with
  | ofNat n => exact signs.1 n
  | negSucc n =>
    have h : -(Int.negSucc n + 1) = (n : Int) := by
      rw [Int.negSucc_eq, Int.neg_add, Int.neg_neg, Int.add_neg_cancel_right]
    exact (signs.2 n).trans (congrArg Int.NonNeg h).symm

theorem notLEIff : (type_of% @Int.not_le_eq) ↔ ComplementedSigns := by
  refine ⟨signsOfWeak, ?_⟩
  intro signs a b
  change (¬ Int.NonNeg (b - a)) = Int.NonNeg (a - (b + 1))
  have shape : -((b - a) + 1) = a - (b + 1) := by
    rw [Int.neg_add, Int.neg_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]
  exact (complement signs _).trans (congrArg Int.NonNeg shape)

theorem notGEIff : (type_of% @Int.not_ge_eq) ↔ ComplementedSigns := reverseNonStrict.trans notLEIff
theorem notLTIff : (type_of% @Int.not_lt_eq) ↔ ComplementedSigns := notStrictIffNotWeak.trans notLEIff
theorem notGTIff : (type_of% @Int.not_gt_eq) ↔ ComplementedSigns := reverseStrict.trans notLTIff

private theorem positiveMultiplier (k : Int) : Int.blt' 0 k = true ↔ 0 < k := by
  cases k with
  | ofNat n =>
    change Nat.blt 0 n = true ↔ _
    cases n with
    | zero => exact ⟨fun h => Bool.noConfusion h, fun neg => (Int.lt_irrefl _ neg).elim⟩
    | succ n => exact ⟨fun _ => Int.natCast_pos.mpr (Nat.zero_lt_succ n), fun _ => rfl⟩
  | negSucc n =>
    exact ⟨fun h => Bool.noConfusion h,
      fun pos => (Int.not_lt_of_ge (Int.le_of_lt (Int.negSucc_lt_zero _)) pos).elim⟩

/-- The rounded inequality test compares the ceiling of the difference with zero. -/
def CeilingOrder := ∀ a b k : Int, 0 < k → (a ≤ b) = (cdiv (a - b) k ≤ 0)

private theorem ceilingWithRemainder (x k r : Int) (positive : 0 < k) :
    cdiv (x * k + cmod r k) k = x := by
  have nz := Int.ne_of_gt positive
  unfold cdiv cmod
  rw [Int.neg_add, ← Int.neg_mul, Int.neg_neg, Int.mul_add_ediv_right _ _ nz,
    Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ nz) (Int.emod_lt_of_pos _ positive),
    Int.add_zero, Int.neg_neg]

theorem tightOrderIff : (type_of% @norm_le_coeff_tight) ↔ CeilingOrder := by
  constructor
  · intro rule a b k positive
    apply rule (.leaf 0) (.num a) (.num b) (.num (cdiv (a - b) k)) k
    unfold norm_le_coeff_tight_cert
    rw [literalDifference]
    exact Bool.and_eq_true_iff.mpr ⟨(positiveMultiplier k).mpr positive,
      Bool.and_eq_true_iff.mpr ⟨rfl, (reflectedComparison _ _).mpr rfl⟩⟩
  · intro law ctx lhs rhs p k cert
    obtain ⟨test, divisible, comparison⟩ := (Bool.and_eq_true_iff.mp cert).imp_right Bool.and_eq_true_iff.mp
    have positive := (positiveMultiplier _).mp test
    have same := (reflectedComparison _ _).mp comparison
    have value := Poly.denote_div_eq_of_divCoeffs ctx (lhs.sub rhs).norm k divisible
    rw [← same, Expr.denote_norm] at value
    have rounded := ceilingWithRemainder (p.denote ctx) k (lhs.sub rhs).norm.getConst positive
    rw [value, ← Poly.denote'_eq_denote] at rounded
    exact (law _ _ _ positive).trans (congrArg (· ≤ 0) rounded)

theorem divCoeffFalseIff : (type_of% @eq_eq_false_of_divCoeff) ↔ NegativeEquality := by
  constructor
  · intro rule a b different
    let d := a - b
    let k : Int := (d.natAbs + 1 : Nat)
    have positive : 0 < k := Int.natCast_pos.mpr (Nat.zero_lt_succ _)
    have small : d.natAbs < k.natAbs := Nat.lt_succ_self _
    have nonzero : d ≠ 0 := fun h => different (Int.sub_eq_zero.mp h)
    have nondvd : ¬ k ∣ -d := fun divides => nonzero
      (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.dvd_neg.mp divides) small)
    have remainder := (Int.emod_pos_of_not_dvd nondvd).resolve_left (Int.ne_of_gt positive)
    apply rule (.leaf 0) (.num a) (.num b) k
    unfold unsatEqDivCoeffCert
    rw [literalDifference]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨rfl, Bool.and_eq_true_iff.mpr ⟨(positiveMultiplier k).mpr positive, ?_⟩⟩
    exact decide_eq_true (Int.neg_neg_of_pos remainder)
  · intro law ctx lhs rhs k cert
    apply law
    intro equality
    obtain ⟨divisible, test, reduced⟩ := (Bool.and_eq_true_iff.mp cert).imp_right Bool.and_eq_true_iff.mp
    have positive := (positiveMultiplier _).mp test
    let p := (lhs.sub rhs).norm
    have negative : cmod p.getConst k < 0 := of_decide_eq_true reduced
    have value := Poly.denote_div_eq_of_divCoeffs ctx p k divisible
    change (Poly.div k p).denote ctx * k + cmod p.getConst k = _ at value
    have zero : p.denote ctx = 0 :=
      (Expr.denote_norm ctx (lhs.sub rhs)).trans (Int.sub_eq_zero.mpr equality)
    rw [zero] at value
    have product := Int.neg_eq_of_add_eq_zero ((Int.add_comm _ _).trans value)
    have divides : k ∣ -cmod p.getConst k := ⟨(p.div k).denote ctx, product.trans (Int.mul_comm _ _)⟩
    have low := Int.le_of_dvd (Int.neg_pos_of_neg negative) divides
    have high := Int.neg_lt_neg (cmod_gt_of_pos p.getConst positive)
    rw [Int.neg_neg] at high
    exact (Int.not_le_of_gt high) low

private theorem scaledNumber (k x : Int) (nz : k ≠ 0) :
    (Poly.num x).mul_k k = .num (k * x) := by
  unfold Poly.mul_k
  cases h : k.beq' 0 with
  | false => rfl
  | true =>
    have zero := (reflectedComparison (.num k) (.num 0)).mp h
    exact (nz (Poly.num.inj zero)).elim

private theorem scaledLiteral (a b x k : Int) (pos : 0 < k) (diff : a - b = k * x) :
    norm_eq_coeff_cert (.num a) (.num b) (.num x) k := by
  unfold norm_eq_coeff_cert
  rw [literalDifference, diff, scaledNumber k x (Int.ne_of_gt pos),
    (reflectedComparison _ _).mpr rfl, (positiveMultiplier k).mpr pos]
  rfl

private theorem valueOfScaledCertificate (c : Context) (l r : Int.Internal.Linear.Expr) (p : Poly) (k : Int)
    (cert : norm_eq_coeff_cert l r p k) :
    0 < k ∧ l.denote c - r.denote c = k * p.denote' c := by
  obtain ⟨test, pos⟩ := Bool.and_eq_true_iff.mp cert
  have same := (reflectedComparison _ _).mp test
  have equality := congrArg (Poly.denote c) same
  rw [Expr.denote_norm, Poly.mul_k_eq_mul, Poly.denote_mul, ← Poly.denote'_eq_denote] at equality
  exact ⟨(positiveMultiplier k).mp pos, equality⟩

def ScaledEquality := ∀ a b x k : Int, 0 < k → a - b = k * x → (a = b) = (x = 0)
def ScaledOrder := ∀ a b x k : Int, 0 < k → a - b = k * x → (a ≤ b) = (x ≤ 0)
theorem scaledEqualityIff : (type_of% @norm_eq_coeff) ↔ ScaledEquality := by
  constructor
  · intro rule a b x k pos diff
    exact rule (.leaf 0) (.num a) (.num b) (.num x) k (scaledLiteral _ _ _ _ pos diff)
  · intro law c l r p k cert
    obtain ⟨pos, diff⟩ := valueOfScaledCertificate c l r p k cert
    exact law _ _ _ _ pos diff
theorem scaledOrderIff : (type_of% @norm_le_coeff) ↔ ScaledOrder := by
  constructor
  · intro rule a b x k pos diff
    exact rule (.leaf 0) (.num a) (.num b) (.num x) k (scaledLiteral _ _ _ _ pos diff)
  · intro law c l r p k cert
    obtain ⟨pos, diff⟩ := valueOfScaledCertificate c l r p k cert
    exact law _ _ _ _ pos diff

private theorem literalNorm (b : Int) : (Expr.num b).norm = .num b := by
  change (Expr.toPoly'.go 1 (.num b) (.num 0)).norm = _
  rw [numeralTerms, Int.one_mul, Int.add_zero]
  rfl

def RefutedDivisibility := ∀ a b : Int, ¬ a ∣ b → (a ∣ b) = False

theorem noDvdIff : (type_of% @dvd_eq_false) ↔ RefutedDivisibility := by
  constructor
  · letI : BEq Int := @instBEqOfDecidableEq Int Int.instDecidableEq
    intro rule a b no
    apply rule (.leaf 0) a (.num b)
    rw [literalNorm]
    change (b % a != 0) = true
    exact bne_iff_ne.mpr fun h => no (Int.dvd_of_emod_eq_zero h)
  · intro law c k e cert
    apply law
    have value : e.norm.denote' c = e.denote c := (Poly.denote'_eq_denote ..).trans (Expr.denote_norm c e)
    exact fun yes => dvd_unsat c k e.norm cert (value ▸ yes)

def DivisibilityCancellation := ∀ a b k : Int, k ≠ 0 → (k * a ∣ k * b) = (a ∣ b)

theorem dvdGcdIff : (type_of% @norm_dvd_gcd) ↔ DivisibilityCancellation := by
  constructor
  · letI : BEq Int := @instBEqOfDecidableEq Int Int.instDecidableEq
    intro rule a b k nz
    apply rule (.leaf 0) _ (.num (k * b)) a (.num b) k
    unfold norm_dvd_gcd_cert dvd_coeff_cert
    rw [literalNorm, scaledNumber k b nz]
    exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr nz, Bool.and_eq_true_iff.mpr
      ⟨(reflectedComparison (.num (k * a)) _).mpr rfl, (reflectedComparison _ _).mpr rfl⟩⟩
  · letI : BEq Int := @instBEqOfDecidableEq Int Int.instDecidableEq
    intro law c k₁ e k₂ p g cert
    obtain ⟨nz, both⟩ := Bool.and_eq_true_iff.mp cert
    obtain ⟨factors, poly⟩ := Bool.and_eq_true_iff.mp both
    have left := Poly.num.inj ((reflectedComparison (.num k₁) (.num (g * k₂))).mp factors)
    have values := congrArg (Poly.denote c) ((reflectedComparison _ _).mp poly)
    rw [Expr.denote_norm, Poly.mul_k_eq_mul, Poly.denote_mul, ← Poly.denote'_eq_denote] at values
    calc
      (k₁ ∣ e.denote c) = (g * k₂ ∣ g * p.denote' c) := by rw [left, values]
      _ = _ := law _ _ _ (bne_iff_ne.mp nz)

def equivalences := [(``norm_eq, ``EqualityDifference, ``eqNormIff),
  (``norm_eq_var, ``EqualityDifference, ``eqVarIff),
  (``norm_eq_var_const, ``EqualityDifference, ``eqVarConstIff), (``norm_le, ``OrderDifference, ``leNormIff),
  (``eq_eq_true, ``ReflexiveEq, ``posEqIff), (``eq_eq_false, ``NegativeEquality, ``negEqIff),
  (``le_eq_true, ``PositiveOrder, ``posLeIff), (``le_eq_false, ``NegativeOrder, ``negLeIff),
  (``dvd_eq_false, ``RefutedDivisibility, ``noDvdIff), (``norm_dvd_gcd, ``DivisibilityCancellation, ``dvdGcdIff),
  (``norm_le_coeff_tight, ``CeilingOrder, ``tightOrderIff),
  (``eq_eq_false_of_divCoeff, ``NegativeEquality, ``divCoeffFalseIff),
  (``Poly.beq'_eq, ``PolynomialEqualityForms, ``polynomialEqualityIff),
  (``norm_eq_coeff, ``ScaledEquality, ``scaledEqualityIff), (``norm_le_coeff, ``ScaledOrder, ``scaledOrderIff),
  (``Int.not_le_eq, ``ComplementedSigns, ``notLEIff), (``Int.not_lt_eq, ``ComplementedSigns, ``notLTIff),
  (``Int.not_ge_eq, ``ComplementedSigns, ``notGEIff), (``Int.not_gt_eq, ``ComplementedSigns, ``notGTIff)]

open Lean in
run_cmd
  let env ← getEnv
  for name in [``doubledOrder, ``doubledOrderTight, ``doubledEquality,
      ``signOfNotLE, ``signOfNotGE, ``signOfNotLT, ``signOfNotGT, ``reverseNonStrict, ``reverseStrict] do
    unless (← collectAxioms name).isEmpty do throwError "integer reduction {name} uses axioms"
  for law in [``DoubledOrder, ``DoubledEquality, ``NegativeSuccessorSign, ``NaturalSign] do
    let some (.defnInfo info) := env.find? law | throwError "missing integer reflection {law}"
    let arg := if law == ``DoubledOrder || law == ``DoubledEquality then
      mkApp (mkConst ``Int.ofNat) (mkNatLit 1) else mkNatLit 0
    let some (_, lhs, rhs) := (info.value.bindingBody!.instantiate1 arg).eq?
      | throwError "expected equality of propositions in {law}"
    if Kernel.isDefEqGuarded env {} lhs rhs then
      throwError "the specialized integer reflection {law} is now definitional"

def witnesses : List (Name × Name × Name) := [
  (``Int.not_le_eq, ``NegativeSuccessorSign, ``signOfNotLE),
  (``Int.not_ge_eq, ``NegativeSuccessorSign, ``signOfNotGE),
  (``Int.not_lt_eq, ``NaturalSign, ``signOfNotLT),
  (``Int.not_gt_eq, ``NaturalSign, ``signOfNotGT),
  (``norm_eq_coeff, ``DoubledEquality, ``doubledEquality),
  (``norm_le_coeff, ``DoubledOrder, ``doubledOrder),
  (``norm_eq_var_const, ``AddOneEqOne, ``addOneEqOne),
  (``norm_le_coeff_tight, ``OddBound, ``oddBound),
  (``Poly.beq'_eq, ``LiteralReflection, ``literalReflection),
  (``norm_dvd_gcd, ``DoubledDivisibility, ``doubledDivisibility),
  (``eq_eq_false, ``SuccessorFalse, ``successorFalse),
  (``eq_eq_false_of_divCoeff, ``ZeroOneFalse, ``zeroOneFalse),
  (``dvd_eq_false, ``TwoDividesOneFalse, ``twoDividesOneFalse)]

end IntegerCancellation

open Nat.Internal.Linear Int.Internal.Linear NaturalCertificates IntegerCancellation in
/-- Each row gives the official site, consequence, specialized proof and the proof over an
arbitrary Boolean test. Empty-kernel replay uses the latter because the official matcher
carries an axiom dependency in the implementation of its constructor mask. -/
def linearCertificates : List (Name × Name × Name × Name) := [
  (``PolyCnstr.eq_true_of_isValid, ``ZeroTrue, ``validIff, ``validCertificateIff),
  (``PolyCnstr.eq_false_of_isUnsat, ``PositiveFalse, ``unsatIff, ``unsatCertificateIff),
  (``ExprCnstr.eq_true_of_isValid, ``ReflexiveTrue, ``ofExprValid, ``exprValid),
  (``ExprCnstr.eq_false_of_isUnsat, ``NaturalCertificates.SuccessorFalse, ``ofExprUnsat, ``exprUnsat),
  (``eq_eq_true, ``ReflexiveEq, ``ofValidEq, ``reflexiveEqOfTest),
  (``le_eq_true, ``ReflexiveLE, ``ofValidLE, ``reflexiveLEOfTest),
  (``le_eq_false, ``SuccessorLEFalse, ``ofUnsatLE, ``successorLEOfTest)]

namespace RingEquality

open Lean.Grind Lean.Grind.CommRing

/-- Equality propositions on equal and unequal values have fixed Boolean forms. -/
def EqualityForms (α : Type) : Prop :=
  (∀ a : α, (a = a) = (true = true)) ∧
  (∀ a b : α, a ≠ b → (a = b) = (false = true))

private theorem comparisonIff {α : Type} (test : α → α → Bool)
    (reflect : ∀ a b, test a b = true ↔ a = b) :
    (∀ a b, (test a b = true) = (a = b)) ↔ EqualityForms α := by
  constructor
  · intro rule
    constructor
    · intro a
      exact (rule a a).symm.trans (congrArg (· = true) ((reflect a a).mpr rfl))
    · intro a b ne
      cases hit : test a b with
      | false => exact (rule a b).symm.trans (congrArg (· = true) hit)
      | true => exact (ne ((reflect a b).mp hit)).elim
  · intro forms a b
    cases hit : test a b with
    | false =>
      exact (forms.2 a b (fun h => Bool.noConfusion (hit.symm.trans ((reflect a b).mpr h)))).symm
    | true =>
      cases (reflect a b).mp hit
      exact (forms.1 a).symm

private theorem bothTrue (a b : Bool) :
    (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> constructor <;> intro h <;>
    first | exact ⟨rfl, rfl⟩ | exact rfl | exact nomatch h | exact nomatch h.1 | exact nomatch h.2

private theorem natRefl (a : Nat) : a.beq a = true := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

private theorem powerReflect (p q : Power) : p.beq' q = true ↔ p = q := by
  cases p with
  | mk x k =>
    cases q with
    | mk y l =>
      constructor
      · intro h
        obtain ⟨hx, hk⟩ := (bothTrue _ _).mp h
        cases Nat.eq_of_beq_eq_true hx
        cases Nat.eq_of_beq_eq_true hk
        rfl
      · intro h
        cases h
        exact (bothTrue _ _).mpr ⟨natRefl _, natRefl _⟩

private theorem monReflect (m n : Mon) : m.beq' n = true ↔ m = n := by
  induction m generalizing n with
  | unit => cases n <;> constructor <;> intro h <;> first | rfl | exact nomatch h
  | mult p m ih =>
    cases n with
    | unit => constructor <;> intro h <;> exact nomatch h
    | mult q n =>
      constructor
      · intro h
        obtain ⟨hp, hm⟩ := (bothTrue _ _).mp h
        cases (powerReflect p q).mp hp
        cases (ih n).mp hm
        rfl
      · intro h
        cases h
        exact (bothTrue _ _).mpr ⟨(powerReflect ..).mpr rfl, (ih _).mpr rfl⟩

private theorem intReflect (a b : Int) : a.beq' b = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;>
    first | cases Nat.eq_of_beq_eq_true h; rfl | cases h; exact natRefl _ | exact nomatch h

private theorem polyReflect (p q : Poly) : p.beq' q = true ↔ p = q := by
  induction p generalizing q with
  | num a =>
    cases q with
    | num b => exact ⟨fun h => congrArg Poly.num ((intReflect a b).mp h),
        fun h => (intReflect a b).mpr (Poly.num.inj h)⟩
    | add => constructor <;> intro h <;> exact nomatch h
  | add a m p ih =>
    cases q with
    | num => constructor <;> intro h <;> exact nomatch h
    | add b n q =>
      constructor
      · intro h
        obtain ⟨ha, rest⟩ := (bothTrue _ _).mp h
        obtain ⟨hm, hp⟩ := (bothTrue _ _).mp rest
        cases (intReflect a b).mp ha
        cases (monReflect m n).mp hm
        cases (ih q).mp hp
        rfl
      · intro h
        cases h
        exact (bothTrue _ _).mpr ⟨(intReflect ..).mpr rfl,
          (bothTrue _ _).mpr ⟨(monReflect ..).mpr rfl, (ih _).mpr rfl⟩⟩

abbrev PowerEquality := EqualityForms Power
abbrev MonomialEquality := EqualityForms Mon
abbrev PolynomialEquality := EqualityForms Poly

theorem powerComparisonIff : (type_of% @Power.beq'_eq) ↔ PowerEquality :=
  comparisonIff _ powerReflect

theorem monomialComparisonIff : (type_of% @Mon.beq'_eq) ↔ MonomialEquality :=
  comparisonIff _ monReflect

theorem polynomialComparisonIff : (type_of% @Poly.beq'_eq) ↔ PolynomialEquality :=
  comparisonIff _ polyReflect


/-- Identifying equality propositions before and after subtracting the right side. -/
abbrev Difference {α : Type u} [Ring α] : Prop :=
  ∀ a b : α, (a = b) = (a - b = 0)

/-- The pinned two-variable context sends the comparison to its difference against zero. -/
private theorem specialize {α : Type u} [Ring α] (a b : α)
    (rule : (Expr.denote (.branch 1 (.leaf a) (.leaf b)) (.var 0) =
             Expr.denote (.branch 1 (.leaf a) (.leaf b)) (.var 1)) =
            (Expr.denote (.branch 1 (.leaf a) (.leaf b)) (.sub (.var 0) (.var 1)) =
             Expr.denote (.branch 1 (.leaf a) (.leaf b)) (.num 0))) :
    (a = b) = (a - b = 0) := rule

theorem commutative : (type_of% @eq_norm_expr.{u}) ↔
    (∀ {α : Type u} [CommRing α], Difference (α := α)) := by
  constructor
  · intro rule α _ a b
    exact specialize a b (rule (.branch 1 (.leaf a) (.leaf b)) (.var 0) (.var 1)
      (.sub (.var 0) (.var 1)) (.num 0) rfl)
  · intro dif α _ ctx l r s t cert
    have poly := OmegaChecks.InitPort.Alternatives.polyEqOfBeq
      (p := (l.sub r).toPoly_k) (q := (s.sub t).toPoly_k) cert
    have same := congrArg (Poly.denote ctx) poly
    rw [Expr.toPoly_k_eq_toPoly, Expr.toPoly_k_eq_toPoly, Expr.denote_toPoly, Expr.denote_toPoly] at same
    exact (dif _ _).trans ((congrArg (fun d : α => d = 0) same).trans (dif _ _).symm)

theorem noncommutative : (type_of% @eq_norm_expr_nc.{u}) ↔
    (∀ {α : Type u} [Ring α], Difference (α := α)) := by
  constructor
  · intro rule α _ a b
    exact specialize a b (rule (.branch 1 (.leaf a) (.leaf b)) (.var 0) (.var 1)
      (.sub (.var 0) (.var 1)) (.num 0) rfl)
  · intro dif α _ ctx l r s t cert
    have poly := OmegaChecks.InitPort.Alternatives.polyEqOfBeq
      (p := (l.sub r).toPoly_nc) (q := (s.sub t).toPoly_nc) cert
    have same := congrArg (Poly.denote ctx) poly
    rw [Expr.denote_toPoly_nc, Expr.denote_toPoly_nc] at same
    exact (dif _ _).trans ((congrArg (fun d : α => d = 0) same).trans (dif _ _).symm)

end RingEquality

end OmegaChecks.InitBoundaries
