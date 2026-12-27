/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Ring.Division
public import OmegaMath.Data.Finite.Tested

/-!
Omega original.

Subspaces of a coordinate space `K ^ d` over a division ring `K` that need not be commutative.
Vectors are functions on `d` indices, scalars multiply from the left, and a subspace is given by
its Boolean membership function. Over the opposite ring the same definitions describe subspaces
with scalars multiplying from the right. When `K` is numbered, the span of one or two vectors is
such a subspace.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteGeometry

open Omega Omega.FiniteCount Omega.FiniteIndex

variable {A : Type u} {relation : A → A → Prop} {R : RingOps A relation} {d : Nat}

/-! ### Vectors -/

/-- Vectors with `d` coordinates. -/
abbrev Vec (A : Type u) (d : Nat) : Type u := FiniteIndex d → A

/-- Vectors are compared in every coordinate. -/
abbrev VecEq (R : RingOps A relation) : Vec A d → Vec A d → Prop := Pointwise R.eqv

/-- The vector with all coordinates zero. -/
def zero (R : RingOps A relation) : Vec A d := fun _ => R.zero

/-- The coordinatewise sum of two vectors. -/
def add (R : RingOps A relation) (v w : Vec A d) : Vec A d := fun i => R.add (v i) (w i)

/-- The multiple `a v`, with the scalar on the left in every coordinate. -/
def smul (R : RingOps A relation) (a : A) (v : Vec A d) : Vec A d := fun i => R.mul a (v i)

/-- The comparison of vectors is an equivalence relation. -/
theorem vecEquivalence (law : R.Laws) : Equivalence (VecEq (d := d) R) :=
  pointwiseEquivalence ⟨law.refl, law.symm, law.trans⟩

/-- Sums of equal vectors are equal. -/
theorem add_congr (law : R.Laws) {v v' w w' : Vec A d} (h : VecEq R v v') (g : VecEq R w w') :
    VecEq R (add R v w) (add R v' w') :=
  fun i => law.add_congr (h i) (g i)

/-- Multiples of equal vectors by equal scalars are equal. -/
theorem smul_congr (law : R.Laws) {a b : A} {v w : Vec A d} (h : R.eqv a b) (g : VecEq R v w) :
    VecEq R (smul R a v) (smul R b w) :=
  fun i => law.mul_congr h (g i)

/-- Two scalars applied one after the other are the product applied once. -/
theorem smul_smul (law : R.Laws) (a b : A) (v : Vec A d) :
    VecEq R (smul R a (smul R b v)) (smul R (R.mul a b) v) :=
  fun i => law.symm (law.mul_assoc a b (v i))

/-! ### Subspaces -/

/-- The predicate is closed under the vector space operations: it respects the comparison of
vectors, holds at zero, and passes to sums and to left multiples. -/
def IsLinear (R : RingOps A relation) (P : Vec A d → Prop) : Prop :=
  And (Respects (VecEq R) P) (And (P (zero R))
    (And (∀ v w, P v → P w → P (add R v w)) (∀ a v, P v → P (smul R a v))))

/-- A subspace of `K ^ d` with a Boolean membership function. -/
structure Subspace (R : RingOps A relation) (d : Nat) where
  member : Vec A d → Bool
  linear : IsLinear R (fun v => Eq (member v) .true)

namespace Subspace

/-- The vector `v` lies in the subspace `U`. -/
def Has (U : Subspace R d) (v : Vec A d) : Prop := Eq (U.member v) .true

/-- Every vector of `U` lies in `W`. -/
def Le (U W : Subspace R d) : Prop := ∀ v, U.Has v → W.Has v

/-- The two subspaces have the same vectors. -/
def Same (U W : Subspace R d) : Prop := ∀ v, Iff (U.Has v) (W.Has v)

/-- The subspace consists of the left multiples of `w`. -/
def IsSpan (U : Subspace R d) (w : Vec A d) : Prop :=
  ∀ v, Iff (U.Has v) (Exists fun a => VecEq R v (smul R a w))

/-- The subspace is one-dimensional: it consists of the multiples of a nonzero vector. -/
def IsLine (U : Subspace R d) : Prop :=
  Exists fun w => And (Not (VecEq R w (zero R))) (U.IsSpan w)

/-- The subspaces `U` and `W` are complements: only zero lies in both, and every vector is the sum
of a vector of `U` and a vector of `W`. -/
def IsComplement (U W : Subspace R d) : Prop :=
  And (∀ v, U.Has v → W.Has v → VecEq R v (zero R))
    (∀ v, Exists fun u => Exists fun w => And (And (U.Has u) (W.Has w)) (VecEq R v (add R u w)))

/-- The map reverses the inclusion of subspaces. -/
def Reversing (f : Subspace R d → Subspace R d) : Prop := ∀ U W, Le U W → Le (f W) (f U)

variable {U W : Subspace R d}

/-- Membership respects the comparison of vectors. -/
theorem has_congr {v w : Vec A d} (e : VecEq R v w) (h : U.Has v) : U.Has w := U.linear.left v w e h

/-- Zero lies in every subspace. -/
theorem has_zero (U : Subspace R d) : U.Has (zero R) := U.linear.right.left

/-- Sums of vectors of a subspace lie in it. -/
theorem has_add {v w : Vec A d} (h : U.Has v) (g : U.Has w) : U.Has (add R v w) :=
  U.linear.right.right.left v w h g

/-- Multiples of vectors of a subspace lie in it. -/
theorem has_smul {v : Vec A d} (a : A) (h : U.Has v) : U.Has (smul R a v) :=
  U.linear.right.right.right a v h

/-- Membership is decided at every vector. -/
theorem has_or_not (U : Subspace R d) (v : Vec A d) : Or (U.Has v) (Not (U.Has v)) :=
  Tested.or_not ⟨U.member, fun _ => Iff.rfl⟩ v

/-- Equality of subspaces is an equivalence relation. -/
theorem sameEquivalence : Equivalence (Same (R := R) (d := d)) :=
  ⟨fun _ _ => Iff.rfl, fun h v => Iff.symm (h v), fun h g v => Iff.trans (h v) (g v)⟩

/-- Subspaces that contain each other are equal. -/
theorem Le.antisymm (h : Le U W) (g : Le W U) : Same U W := fun v => ⟨h v, g v⟩

/-- An order-reversing map sends equal subspaces to equal ones. -/
theorem Reversing.congr {f : Subspace R d → Subspace R d} (hf : Reversing f) (h : Same U W) :
    Same (f U) (f W) :=
  Le.antisymm (hf W U (fun v => (h v).mpr)) (hf U W (fun v => (h v).mp))

/-- The vector itself lies in its span. -/
theorem IsSpan.self (law : R.Laws) {w : Vec A d} (h : U.IsSpan w) : U.Has w :=
  (h w).mpr ⟨R.one, fun i => law.symm (law.one_mul (w i))⟩

/-- **A span is the least subspace with the vector**: it lies in a subspace exactly when the vector
does. -/
theorem IsSpan.le_iff (law : R.Laws) {w : Vec A d} (h : U.IsSpan w) : Iff (Le U W) (W.Has w) :=
  ⟨fun le => le w (h.self law), fun m v hv =>
    let ⟨a, e⟩ := (h v).mp hv
    has_congr (fun i => law.symm (e i)) (has_smul a m)⟩

/-- A closed predicate with a Boolean test is the membership in a subspace. -/
theorem exists_of_tested {P : Vec A d → Prop} (linear : IsLinear R P) (test : Tested P) :
    Exists fun U : Subspace R d => ∀ v, Iff (U.Has v) (P v) :=
  let ⟨m, hm⟩ := test
  ⟨⟨m, fun v w e h => (hm w).mpr (linear.left v w e ((hm v).mp h)), (hm _).mpr linear.right.left,
    fun v w h g => (hm _).mpr (linear.right.right.left v w ((hm v).mp h) ((hm w).mp g)),
    fun a v h => (hm _).mpr (linear.right.right.right a v ((hm v).mp h))⟩, hm⟩

/-- The whole space. -/
def top (R : RingOps A relation) (d : Nat) : Subspace R d :=
  ⟨fun _ => .true, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Every vector lies in the whole space. -/
theorem has_top (v : Vec A d) : (top R d).Has v := rfl

/-! ### Spans over a numbered division ring -/

/-- The combination `a u + b w`. -/
def combine (R : RingOps A relation) (u w : Vec A d) (a b : A) : Vec A d :=
  add R (smul R a u) (smul R b w)

/-- The combinations of two vectors form a closed predicate. -/
theorem linear_combine (law : R.Laws) (u w : Vec A d) :
    IsLinear R (fun v => Exists fun a => Exists fun b => VecEq R v (combine R u w a b)) :=
  ⟨fun _ _ e ⟨a, b, h⟩ => ⟨a, b, fun i => law.symm_trans (e i) (h i)⟩,
    ⟨R.zero, R.zero, fun i => law.symm (law.trans
      (law.add_congr (law.zero_mul (u i)) (law.zero_mul (w i))) (law.add_zero R.zero))⟩,
    fun _ _ ⟨a, b, h⟩ ⟨a', b', g⟩ => ⟨R.add a a', R.add b b', fun i =>
      law.trans (law.add_congr (h i) (g i)) (law.trans (law.add_add_add_comm _ _ _ _)
        (law.symm (law.add_congr (law.add_mul a a' (u i)) (law.add_mul b b' (w i)))))⟩,
    fun c _ ⟨a, b, h⟩ => ⟨R.mul c a, R.mul c b, fun i =>
      law.trans (law.mul_left c (h i)) (law.trans (law.mul_add c _ _)
        (law.symm (law.add_congr (law.mul_assoc c a (u i)) (law.mul_assoc c b (w i)))))⟩⟩

variable {q : Nat}

/-- Two vectors over a numbered ring span a subspace with a Boolean membership function. -/
theorem exists_span_pair (law : R.Laws) (hK : HasNumbering R.eqv q) (u w : Vec A d) :
    Exists fun U : Subspace R d => ∀ v,
      Iff (U.Has v) (Exists fun a => Exists fun b => VecEq R v (combine R u w a b)) :=
  have hE : Equivalence R.eqv := ⟨law.refl, law.symm, law.trans⟩
  exists_of_tested (linear_combine law u w)
    (Tested.exists_of_numbering hE hK
      (fun _ _ _ e ⟨b, h⟩ => ⟨b, fun i => law.trans (h i) (law.add_right (law.mul_right e _) _)⟩)
      (fun a => Tested.exists_of_numbering hE hK
        (fun _ _ _ e h i => law.trans (h i) (law.add_left _ (law.mul_right e _)))
        (fun b => HasNumbering.tested (vecEquivalence law) (HasNumbering.functions hE hK d)
          (combine R u w a b))))

/-- Every vector over a numbered ring has a span with a Boolean membership function. -/
theorem exists_span (law : R.Laws) (hK : HasNumbering R.eqv q) (w : Vec A d) :
    Exists fun U : Subspace R d => U.IsSpan w :=
  let ⟨U, h⟩ := exists_span_pair law hK (zero R) w
  have drop (a b : A) : VecEq R (combine R (zero R) w a b) (smul R b w) := fun _ =>
    law.trans (law.add_right (law.mul_zero a) _) (law.zero_add _)
  ⟨U, fun v => Iff.trans (h v) ⟨fun ⟨a, b, e⟩ => ⟨b, fun i => law.trans (e i) (drop a b i)⟩,
    fun ⟨b, e⟩ => ⟨R.zero, b, fun i => law.trans (e i) (law.symm (drop R.zero b i))⟩⟩⟩

/-- **A nonzero multiple spans the same line**: if `w` lies in the span of `u` and is not zero, then
`u` is a multiple of `w`. -/
theorem IsSpan.exchange (law : R.Laws) (div : R.IsDivision) (hK : HasNumbering R.eqv q)
    {u w : Vec A d} (h : U.IsSpan u) (hw : U.Has w) (nonzero : Not (VecEq R w (zero R))) :
    Exists fun a => VecEq R u (smul R a w) :=
  let ⟨a, e⟩ := (h w).mp hw
  have hE : Equivalence R.eqv := ⟨law.refl, law.symm, law.trans⟩
  match (HasNumbering.tested hE hK R.zero).or_not a with
  | .inl z => False.elim (nonzero (fun i => law.trans (e i)
      (law.trans (law.mul_right z _) (law.zero_mul _))))
  | .inr n =>
    let ⟨b, hb⟩ := div.right a n
    ⟨b, fun i => law.symm (law.trans (law.mul_left b (e i))
      (law.trans (law.symm (law.mul_assoc b a (u i)))
        (law.trans (law.mul_right hb _) (law.one_mul _))))⟩

end Subspace

end Omega.FiniteGeometry
