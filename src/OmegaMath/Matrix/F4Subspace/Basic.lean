/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.SmallField.F4

/-!
Omega original.

Vectors with three coordinates and three-by-three matrices over the field with four elements.
Matrices act on column vectors, and two matrices with the same action are equal. Since the
characteristic is two, subtraction is addition.
-/

noncomputable section

@[expose] public section

namespace Omega.F4Subspace

/-- A vector with three coordinates in the field with four elements. -/
structure V3 : Type where
  x : F4
  y : F4
  z : F4

namespace V3

/-- Vectors with equal coordinates are equal. -/
theorem ext {u v : V3} (hx : Eq u.x v.x) (hy : Eq u.y v.y) (hz : Eq u.z v.z) : Eq u v :=
  (Eq.map₂ (fun a b => mk a b u.z) hx hy).trans (congrArg (mk v.x v.y) hz)

/-- The zero vector. -/
def zero : V3 := ⟨.zero, .zero, .zero⟩

/-- The sum of two vectors. -/
def add (u v : V3) : V3 := ⟨u.x.add v.x, u.y.add v.y, u.z.add v.z⟩

/-- The multiple of a vector by a scalar. -/
def smul (c : F4) (v : V3) : V3 := ⟨c.mul v.x, c.mul v.y, c.mul v.z⟩

/-- The value of a row on a column, the sum of the products of their coordinates. -/
def pair (a v : V3) : F4 := ((a.x.mul v.x).add (a.y.mul v.y)).add (a.z.mul v.z)

/-- The Boolean equality test. -/
def beq (u v : V3) : Bool := (F4.beq u.x v.x).and ((F4.beq u.y v.y).and (F4.beq u.z v.z))

/-- A Boolean conjunction is true exactly when both factors are. -/
theorem and_eq_true_iff (a b : Bool) :
    Iff (Eq (a.and b) .true) (And (Eq a .true) (Eq b .true)) :=
  Iff.intro
    (Bool.rec (motive := fun a => Eq (a.and b) .true → And (Eq a .true) (Eq b .true))
      (fun h => False.elim (Bool.ne_false_of_eq_true h rfl)) (fun h => And.intro rfl h) a)
    (fun h => Eq.map₂ Bool.and h.left h.right)

/-- The Boolean test decides equality of vectors. -/
theorem beq_eq_true_iff (u v : V3) : Iff (Eq (beq u v) .true) (Eq u v) :=
  Iff.intro
    (fun h =>
      have h₁ := (and_eq_true_iff _ _).mp h
      have h₂ := (and_eq_true_iff _ _).mp h₁.right
      ext ((F4.beq_eq_true_iff _ _).mp h₁.left) ((F4.beq_eq_true_iff _ _).mp h₂.left)
        ((F4.beq_eq_true_iff _ _).mp h₂.right))
    (fun h => (and_eq_true_iff _ _).mpr (And.intro
      ((F4.beq_eq_true_iff _ _).mpr (congrArg x h))
      ((and_eq_true_iff _ _).mpr (And.intro
        ((F4.beq_eq_true_iff _ _).mpr (congrArg y h))
        ((F4.beq_eq_true_iff _ _).mpr (congrArg z h))))))

/-- Two vectors are equal or different. -/
theorem em (u v : V3) : Or (Eq u v) (Not (Eq u v)) :=
  Bool.rec (motive := fun t => Eq (beq u v) t → Or (Eq u v) (Not (Eq u v)))
    (fun h => Or.inr (fun e => Bool.ne_false_of_eq_true ((beq_eq_true_iff u v).mpr e) h))
    (fun h => Or.inl ((beq_eq_true_iff u v).mp h)) (beq u v) rfl

/-- Addition of vectors is commutative. -/
theorem add_comm (u v : V3) : Eq (u.add v) (v.add u) :=
  ext (F4.add_comm _ _) (F4.add_comm _ _) (F4.add_comm _ _)

/-- Addition of vectors is associative. -/
theorem add_assoc (u v w : V3) : Eq ((u.add v).add w) (u.add (v.add w)) :=
  ext (F4.add_assoc _ _ _) (F4.add_assoc _ _ _) (F4.add_assoc _ _ _)

/-- Zero is a right neutral element. -/
theorem add_zero (v : V3) : Eq (v.add zero) v :=
  ext (F4.add_zero _) (F4.add_zero _) (F4.add_zero _)

/-- Zero is a left neutral element. -/
theorem zero_add (v : V3) : Eq (zero.add v) v := rfl

/-- Every vector is its own negative. -/
theorem add_self (v : V3) : Eq (v.add v) zero :=
  ext (F4.add_self _) (F4.add_self _) (F4.add_self _)

/-- Adding the same vector twice changes nothing. -/
theorem add_add_self (u v : V3) : Eq ((u.add v).add v) u :=
  (add_assoc u v v).trans ((congrArg (add u) (add_self v)).trans (add_zero u))

/-- A vector added twice on the left cancels. -/
theorem add_self_add (u v : V3) : Eq (u.add (u.add v)) v :=
  (add_assoc u u v).symm.trans (congrArg (fun t => add t v) (add_self u))

/-- Two vectors with sum zero are equal. -/
theorem eq_of_add_eq_zero {u v : V3} (h : Eq (u.add v) zero) : Eq u v :=
  (add_add_self u v).symm.trans (congrArg (fun t => add t v) h)

/-- The middle terms of two sums can be exchanged. -/
theorem add_add_add_comm (a b c d : V3) :
    Eq ((a.add b).add (c.add d)) ((a.add c).add (b.add d)) :=
  ext (F4.ringLaws.add_add_add_comm _ _ _ _) (F4.ringLaws.add_add_add_comm _ _ _ _)
    (F4.ringLaws.add_add_add_comm _ _ _ _)

/-- Multiples distribute over a sum of vectors. -/
theorem smul_add (c : F4) (u v : V3) : Eq (smul c (u.add v)) ((smul c u).add (smul c v)) :=
  ext (F4.mul_add _ _ _) (F4.mul_add _ _ _) (F4.mul_add _ _ _)

/-- Multiples distribute over a sum of scalars. -/
theorem add_smul (c d : F4) (v : V3) : Eq (smul (c.add d) v) ((smul c v).add (smul d v)) :=
  ext (F4.ringLaws.add_mul _ _ _) (F4.ringLaws.add_mul _ _ _) (F4.ringLaws.add_mul _ _ _)

/-- A multiple of a multiple is the multiple by the product. -/
theorem smul_smul (c d : F4) (v : V3) : Eq (smul c (smul d v)) (smul (c.mul d) v) :=
  ext (F4.mul_assoc _ _ _).symm (F4.mul_assoc _ _ _).symm (F4.mul_assoc _ _ _).symm

/-- The multiple by one is the vector. -/
theorem one_smul (v : V3) : Eq (smul .one v) v := rfl

/-- The multiple by zero is zero. -/
theorem zero_smul (v : V3) : Eq (smul .zero v) zero := rfl

/-- Every multiple of zero is zero. -/
theorem smul_zero (c : F4) : Eq (smul c zero) zero :=
  ext (F4.mul_zero c) (F4.mul_zero c) (F4.mul_zero c)

/-- A nonzero scalar has an inverse. -/
theorem inv_mul {c : F4} (h : Not (Eq c .zero)) : Eq (c.inv.mul c) .one :=
  (F4.mul_comm _ _).trans ((F4.mul_inv_iff c).mpr h)

/-- A nonzero scalar can be cancelled from a multiple. -/
theorem smul_eq_iff {c : F4} (h : Not (Eq c .zero)) (u v : V3) :
    Iff (Eq (smul c u) v) (Eq u (smul c.inv v)) :=
  Iff.intro
    (fun e => (congrArg (fun t => smul t u) (inv_mul h)).symm.trans
      ((smul_smul _ _ _).symm.trans (congrArg (smul c.inv) e)))
    (fun e => (congrArg (smul c) e).trans ((smul_smul _ _ _).trans
      (congrArg (fun t => smul t v) ((F4.mul_inv_iff c).mpr h))))

/-- The pairing is symmetric. -/
theorem pair_comm (a v : V3) : Eq (pair a v) (pair v a) :=
  Eq.map₂ F4.add (Eq.map₂ F4.add (F4.mul_comm _ _) (F4.mul_comm _ _)) (F4.mul_comm _ _)

/-- The pairing is additive in the column. -/
theorem pair_add (a u v : V3) : Eq (pair a (u.add v)) ((pair a u).add (pair a v)) :=
  (Eq.map₂ F4.add
    ((Eq.map₂ F4.add (F4.mul_add _ _ _) (F4.mul_add _ _ _)).trans
      (F4.ringLaws.add_add_add_comm _ _ _ _)) (F4.mul_add _ _ _)).trans
    (F4.ringLaws.add_add_add_comm _ _ _ _)

private theorem mul_left_comm (a b c : F4) : Eq (a.mul (b.mul c)) (b.mul (a.mul c)) :=
  (F4.mul_assoc a b c).symm.trans
    ((congrArg (fun t => F4.mul t c) (F4.mul_comm a b)).trans (F4.mul_assoc b a c))

/-- The pairing takes a multiple of the column to the multiple of the value. -/
theorem pair_smul (a : V3) (c : F4) (v : V3) : Eq (pair a (smul c v)) (c.mul (pair a v)) :=
  (Eq.map₂ F4.add (Eq.map₂ F4.add (mul_left_comm _ _ _) (mul_left_comm _ _ _))
      (mul_left_comm _ _ _)).trans
    ((congrArg (fun t => F4.add t _) (F4.mul_add _ _ _).symm).trans (F4.mul_add _ _ _).symm)

/-- The pairing with the zero column is zero. -/
theorem pair_zero (a : V3) : Eq (pair a zero) .zero := pair_smul a .zero zero

/-- The pairing is additive in the row. -/
theorem add_pair (a b v : V3) : Eq (pair (a.add b) v) ((pair a v).add (pair b v)) :=
  (pair_comm _ _).trans ((pair_add v a b).trans
    (Eq.map₂ F4.add (pair_comm _ _) (pair_comm _ _)))

/-- The pairing takes a multiple of the row to the multiple of the value. -/
theorem smul_pair (c : F4) (a v : V3) : Eq (pair (smul c a) v) (c.mul (pair a v)) :=
  (pair_comm _ _).trans ((pair_smul v c a).trans (congrArg (F4.mul c) (pair_comm _ _)))

/-- The first coordinate vector. -/
def e₁ : V3 := ⟨.one, .zero, .zero⟩

/-- The second coordinate vector. -/
def e₂ : V3 := ⟨.zero, .one, .zero⟩

/-- The third coordinate vector. -/
def e₃ : V3 := ⟨.zero, .zero, .one⟩

/-- The value of a row on the first coordinate vector is its first coordinate. -/
theorem pair_e₁ (a : V3) : Eq (pair a e₁) a.x :=
  (Eq.map₂ F4.add (Eq.map₂ F4.add (F4.mul_one _) (F4.mul_zero _)) (F4.mul_zero _)).trans
    ((F4.add_zero _).trans (F4.add_zero _))

/-- The value of a row on the second coordinate vector is its second coordinate. -/
theorem pair_e₂ (a : V3) : Eq (pair a e₂) a.y :=
  (Eq.map₂ F4.add (Eq.map₂ F4.add (F4.mul_zero _) (F4.mul_one _)) (F4.mul_zero _)).trans
    (F4.add_zero _)

/-- The value of a row on the third coordinate vector is its third coordinate. -/
theorem pair_e₃ (a : V3) : Eq (pair a e₃) a.z :=
  Eq.map₂ F4.add (Eq.map₂ F4.add (F4.mul_zero _) (F4.mul_zero _)) (F4.mul_one _)

/-- Rows with the same value on every column are equal. -/
theorem ext_pair {a b : V3} (h : ∀ v, Eq (pair a v) (pair b v)) : Eq a b :=
  ext ((pair_e₁ a).symm.trans ((h e₁).trans (pair_e₁ b)))
    ((pair_e₂ a).symm.trans ((h e₂).trans (pair_e₂ b)))
    ((pair_e₃ a).symm.trans ((h e₃).trans (pair_e₃ b)))

/-- Two scalars are equal or different. -/
theorem scalar_em (a b : F4) : Or (Eq a b) (Not (Eq a b)) :=
  Bool.rec (motive := fun t => Eq (F4.beq a b) t → Or (Eq a b) (Not (Eq a b)))
    (fun h => Or.inr (fun e => Bool.ne_false_of_eq_true ((F4.beq_eq_true_iff a b).mpr e) h))
    (fun h => Or.inl ((F4.beq_eq_true_iff a b).mp h)) (F4.beq a b) rfl

/-- A nonzero row takes the value one on some column. -/
theorem exists_pair_eq_one {a : V3} (h : Not (Eq a zero)) :
    Exists (fun v => Eq (pair a v) .one) :=
  have use (e : V3) (c : F4) (he : Eq (pair a e) c) (hc : Not (Eq c .zero)) :
      Exists (fun v => Eq (pair a v) .one) :=
    Exists.intro (smul c.inv e)
      ((pair_smul a c.inv e).trans ((congrArg (F4.mul c.inv) he).trans (inv_mul hc)))
  Or.elim (scalar_em a.x .zero)
    (fun hx => Or.elim (scalar_em a.y .zero)
      (fun hy => Or.elim (scalar_em a.z .zero)
        (fun hz => False.elim (h (ext hx hy hz)))
        (use e₃ a.z (pair_e₃ a)))
      (use e₂ a.y (pair_e₂ a)))
    (use e₁ a.x (pair_e₁ a))

end V3

/-- A three-by-three matrix over the field with four elements, stored by rows. -/
structure M3 : Type where
  row₁ : V3
  row₂ : V3
  row₃ : V3

namespace M3

/-- The action of a matrix on a column vector. -/
def act (X : M3) (v : V3) : V3 := ⟨X.row₁.pair v, X.row₂.pair v, X.row₃.pair v⟩

/-- The product of a row with a matrix, a combination of the rows of the matrix. -/
def rowMul (a : V3) (X : M3) : V3 :=
  ((V3.smul a.x X.row₁).add (V3.smul a.y X.row₂)).add (V3.smul a.z X.row₃)

/-- The product of two matrices. -/
def mul (X Y : M3) : M3 := ⟨rowMul X.row₁ Y, rowMul X.row₂ Y, rowMul X.row₃ Y⟩

/-- The sum of two matrices, which is also their difference. -/
def add (X Y : M3) : M3 := ⟨X.row₁.add Y.row₁, X.row₂.add Y.row₂, X.row₃.add Y.row₃⟩

/-- The multiple of a matrix by a scalar. -/
def smul (c : F4) (X : M3) : M3 := ⟨V3.smul c X.row₁, V3.smul c X.row₂, V3.smul c X.row₃⟩

/-- The zero matrix. -/
def zero : M3 := ⟨.zero, .zero, .zero⟩

/-- The identity matrix. -/
def one : M3 := ⟨V3.e₁, V3.e₂, V3.e₃⟩

/-- The transposed matrix. -/
def transpose (X : M3) : M3 :=
  ⟨⟨X.row₁.x, X.row₂.x, X.row₃.x⟩, ⟨X.row₁.y, X.row₂.y, X.row₃.y⟩,
    ⟨X.row₁.z, X.row₂.z, X.row₃.z⟩⟩

/-- The trace, the sum of the diagonal entries. -/
def trace (X : M3) : F4 := (X.row₁.x.add X.row₂.y).add X.row₃.z

/-- The product of a column and a row, with entries `p i * a j`. -/
def outer (p a : V3) : M3 := ⟨V3.smul p.x a, V3.smul p.y a, V3.smul p.z a⟩

/-- The diagonal matrix with given diagonal entries. -/
def diagonal (a b c : F4) : M3 := ⟨⟨a, .zero, .zero⟩, ⟨.zero, b, .zero⟩, ⟨.zero, .zero, c⟩⟩

/-- The Boolean equality test. -/
def beq (X Y : M3) : Bool :=
  (V3.beq X.row₁ Y.row₁).and ((V3.beq X.row₂ Y.row₂).and (V3.beq X.row₃ Y.row₃))

/-- Matrices with equal rows are equal. -/
theorem ext {X Y : M3} (h₁ : Eq X.row₁ Y.row₁) (h₂ : Eq X.row₂ Y.row₂)
    (h₃ : Eq X.row₃ Y.row₃) : Eq X Y :=
  (Eq.map₂ (fun a b => mk a b X.row₃) h₁ h₂).trans (congrArg (mk Y.row₁ Y.row₂) h₃)

/-- The Boolean test decides equality of matrices. -/
theorem beq_eq_true_iff (X Y : M3) : Iff (Eq (beq X Y) .true) (Eq X Y) :=
  Iff.intro
    (fun h =>
      have h₁ := (V3.and_eq_true_iff _ _).mp h
      have h₂ := (V3.and_eq_true_iff _ _).mp h₁.right
      ext ((V3.beq_eq_true_iff _ _).mp h₁.left) ((V3.beq_eq_true_iff _ _).mp h₂.left)
        ((V3.beq_eq_true_iff _ _).mp h₂.right))
    (fun h => (V3.and_eq_true_iff _ _).mpr (And.intro
      ((V3.beq_eq_true_iff _ _).mpr (congrArg row₁ h))
      ((V3.and_eq_true_iff _ _).mpr (And.intro
        ((V3.beq_eq_true_iff _ _).mpr (congrArg row₂ h))
        ((V3.beq_eq_true_iff _ _).mpr (congrArg row₃ h))))))

/-- Two matrices are equal or different. -/
theorem em (X Y : M3) : Or (Eq X Y) (Not (Eq X Y)) :=
  Bool.rec (motive := fun t => Eq (beq X Y) t → Or (Eq X Y) (Not (Eq X Y)))
    (fun h => Or.inr (fun e => Bool.ne_false_of_eq_true ((beq_eq_true_iff X Y).mpr e) h))
    (fun h => Or.inl ((beq_eq_true_iff X Y).mp h)) (beq X Y) rfl

/-- Matrices with the same action are equal. -/
theorem ext_act {X Y : M3} (h : ∀ v, Eq (X.act v) (Y.act v)) : Eq X Y :=
  ext (V3.ext_pair (fun v => congrArg V3.x (h v))) (V3.ext_pair (fun v => congrArg V3.y (h v)))
    (V3.ext_pair (fun v => congrArg V3.z (h v)))

/-- The action is additive. -/
theorem act_add (X : M3) (u v : V3) : Eq (X.act (u.add v)) ((X.act u).add (X.act v)) :=
  V3.ext (V3.pair_add _ _ _) (V3.pair_add _ _ _) (V3.pair_add _ _ _)

/-- The action respects multiples. -/
theorem act_smul (X : M3) (c : F4) (v : V3) :
    Eq (X.act (V3.smul c v)) (V3.smul c (X.act v)) :=
  V3.ext (V3.pair_smul _ _ _) (V3.pair_smul _ _ _) (V3.pair_smul _ _ _)

/-- Every matrix sends zero to zero. -/
theorem act_zero (X : M3) : Eq (X.act .zero) .zero :=
  V3.ext (V3.pair_zero _) (V3.pair_zero _) (V3.pair_zero _)

/-- The zero matrix sends every vector to zero. -/
theorem zero_act (v : V3) : Eq (zero.act v) .zero := rfl

/-- The identity matrix fixes every vector. -/
theorem one_act (v : V3) : Eq (one.act v) v :=
  V3.ext ((V3.pair_comm _ _).trans (V3.pair_e₁ v)) ((V3.pair_comm _ _).trans (V3.pair_e₂ v))
    ((V3.pair_comm _ _).trans (V3.pair_e₃ v))

/-- The action of a sum is the sum of the actions. -/
theorem add_act (X Y : M3) (v : V3) : Eq ((X.add Y).act v) ((X.act v).add (Y.act v)) :=
  V3.ext (V3.add_pair _ _ _) (V3.add_pair _ _ _) (V3.add_pair _ _ _)

/-- The action of a multiple is the multiple of the action. -/
theorem smul_act (c : F4) (X : M3) (v : V3) : Eq ((smul c X).act v) (V3.smul c (X.act v)) :=
  V3.ext (V3.smul_pair _ _ _) (V3.smul_pair _ _ _) (V3.smul_pair _ _ _)

/-- Pairing the product of a row and a matrix with a column is pairing the row with the image
of the column. -/
theorem rowMul_pair (a : V3) (X : M3) (v : V3) :
    Eq ((rowMul a X).pair v) (a.pair (X.act v)) :=
  (V3.add_pair _ _ _).trans (Eq.map₂ F4.add
    ((V3.add_pair _ _ _).trans (Eq.map₂ F4.add (V3.smul_pair _ _ _) (V3.smul_pair _ _ _)))
    (V3.smul_pair _ _ _))

/-- A product acts by applying the right factor first and the left factor second. -/
theorem mul_act (X Y : M3) (v : V3) : Eq ((X.mul Y).act v) (X.act (Y.act v)) :=
  V3.ext (rowMul_pair _ _ _) (rowMul_pair _ _ _) (rowMul_pair _ _ _)

/-- The product of a column and a row sends a vector to a multiple of the column. -/
theorem outer_act (p a v : V3) : Eq ((outer p a).act v) (V3.smul (a.pair v) p) :=
  V3.ext ((V3.smul_pair _ _ _).trans (F4.mul_comm _ _))
    ((V3.smul_pair _ _ _).trans (F4.mul_comm _ _))
    ((V3.smul_pair _ _ _).trans (F4.mul_comm _ _))

/-- Multiplication of matrices is associative. -/
theorem mul_assoc (X Y Z : M3) : Eq ((X.mul Y).mul Z) (X.mul (Y.mul Z)) :=
  ext_act (fun v => (mul_act _ _ v).trans ((mul_act _ _ _).trans
    ((mul_act _ _ v).trans (congrArg X.act (mul_act _ _ v))).symm))

/-- The identity matrix is a left unit. -/
theorem one_mul (X : M3) : Eq (one.mul X) X :=
  ext_act (fun v => (mul_act _ _ v).trans (one_act _))

/-- The identity matrix is a right unit. -/
theorem mul_one (X : M3) : Eq (X.mul one) X :=
  ext_act (fun v => (mul_act _ _ v).trans (congrArg X.act (one_act v)))

/-- Multiplication distributes over a sum on the right. -/
theorem mul_add (X Y Z : M3) : Eq (X.mul (Y.add Z)) ((X.mul Y).add (X.mul Z)) :=
  ext_act (fun v => (mul_act _ _ v).trans ((congrArg X.act (add_act _ _ v)).trans
    ((act_add _ _ _).trans ((add_act _ _ v).trans
      (Eq.map₂ V3.add (mul_act _ _ v) (mul_act _ _ v))).symm)))

/-- Multiplication distributes over a sum on the left. -/
theorem add_mul (X Y Z : M3) : Eq ((X.add Y).mul Z) ((X.mul Z).add (Y.mul Z)) :=
  ext_act (fun v => (mul_act _ _ v).trans ((add_act _ _ _).trans
    ((add_act _ _ v).trans (Eq.map₂ V3.add (mul_act _ _ v) (mul_act _ _ v))).symm))

/-- Addition of matrices is commutative. -/
theorem add_comm (X Y : M3) : Eq (X.add Y) (Y.add X) :=
  ext (V3.add_comm _ _) (V3.add_comm _ _) (V3.add_comm _ _)

/-- Addition of matrices is associative. -/
theorem add_assoc (X Y Z : M3) : Eq ((X.add Y).add Z) (X.add (Y.add Z)) :=
  ext (V3.add_assoc _ _ _) (V3.add_assoc _ _ _) (V3.add_assoc _ _ _)

/-- The zero matrix is a right neutral element for addition. -/
theorem add_zero (X : M3) : Eq (X.add zero) X :=
  ext (V3.add_zero _) (V3.add_zero _) (V3.add_zero _)

/-- Every matrix is its own negative. -/
theorem add_self (X : M3) : Eq (X.add X) zero :=
  ext (V3.add_self _) (V3.add_self _) (V3.add_self _)

/-- A matrix added twice on the left cancels. -/
theorem add_self_add (X Y : M3) : Eq (X.add (X.add Y)) Y :=
  ext (V3.add_self_add _ _) (V3.add_self_add _ _) (V3.add_self_add _ _)

/-- Transposition reverses products. -/
theorem transpose_mul (X Y : M3) :
    Eq (X.mul Y).transpose (Y.transpose.mul X.transpose) :=
  have column (c : V3 → F4) (a : V3) (h : ∀ r, Eq (c (rowMul r Y))
      (r.pair ⟨c Y.row₁, c Y.row₂, c Y.row₃⟩)) :
      Eq (c (rowMul a Y)) (V3.pair ⟨c Y.row₁, c Y.row₂, c Y.row₃⟩ a) :=
    (h a).trans (V3.pair_comm _ _)
  ext
    (V3.ext (column V3.x X.row₁ (fun _ => rfl)) (column V3.x X.row₂ (fun _ => rfl))
      (column V3.x X.row₃ (fun _ => rfl)))
    (V3.ext (column V3.y X.row₁ (fun _ => rfl)) (column V3.y X.row₂ (fun _ => rfl))
      (column V3.y X.row₃ (fun _ => rfl)))
    (V3.ext (column V3.z X.row₁ (fun _ => rfl)) (column V3.z X.row₂ (fun _ => rfl))
      (column V3.z X.row₃ (fun _ => rfl)))

private theorem sum_swap (a b c d e f g h i : F4) :
    Eq ((((a.add b).add c).add ((d.add e).add f)).add ((g.add h).add i))
      ((((a.add d).add g).add ((b.add e).add h)).add ((c.add f).add i)) :=
  have swap := F4.ringLaws.add_add_add_comm
  (congrArg (fun t => F4.add t ((g.add h).add i)) ((swap (a.add b) c (d.add e) f).trans
    (congrArg (fun t => F4.add t (c.add f)) (swap a b d e)))).trans
    ((swap ((a.add d).add (b.add e)) (c.add f) (g.add h) i).trans
      (congrArg (fun t => F4.add t ((c.add f).add i)) (swap (a.add d) (b.add e) g h)))

/-- The trace of a product does not depend on the order of the factors. -/
theorem trace_mul_comm (X Y : M3) : Eq (X.mul Y).trace (Y.mul X).trace :=
  have swap := sum_swap
    (X.row₁.x.mul Y.row₁.x) (X.row₁.y.mul Y.row₂.x) (X.row₁.z.mul Y.row₃.x)
    (X.row₂.x.mul Y.row₁.y) (X.row₂.y.mul Y.row₂.y) (X.row₂.z.mul Y.row₃.y)
    (X.row₃.x.mul Y.row₁.z) (X.row₃.y.mul Y.row₂.z) (X.row₃.z.mul Y.row₃.z)
  swap.trans (Eq.map₂ F4.add (Eq.map₂ F4.add
    (Eq.map₂ F4.add (Eq.map₂ F4.add (F4.mul_comm _ _) (F4.mul_comm _ _)) (F4.mul_comm _ _))
    (Eq.map₂ F4.add (Eq.map₂ F4.add (F4.mul_comm _ _) (F4.mul_comm _ _)) (F4.mul_comm _ _)))
    (Eq.map₂ F4.add (Eq.map₂ F4.add (F4.mul_comm _ _) (F4.mul_comm _ _)) (F4.mul_comm _ _)))

/-- The trace of a sum is the sum of the traces. -/
theorem trace_add (X Y : M3) : Eq (X.add Y).trace (X.trace.add Y.trace) :=
  (congrArg (fun t => F4.add t (X.row₃.z.add Y.row₃.z))
    (F4.ringLaws.add_add_add_comm X.row₁.x Y.row₁.x X.row₂.y Y.row₂.y)).trans
    (F4.ringLaws.add_add_add_comm _ _ _ _)

/-- The diagonal matrix multiplies each coordinate by its entry. -/
theorem diagonal_act (a b c : F4) (v : V3) :
    Eq ((diagonal a b c).act v) ⟨a.mul v.x, b.mul v.y, c.mul v.z⟩ :=
  V3.ext ((F4.add_zero _).trans (F4.add_zero _)) (F4.add_zero _) rfl

/-- Diagonal matrices are multiplied entry by entry. -/
theorem diagonal_mul (a b c a' b' c' : F4) :
    Eq ((diagonal a b c).mul (diagonal a' b' c'))
      (diagonal (a.mul a') (b.mul b') (c.mul c')) :=
  ext_act (fun v => (mul_act _ _ v).trans ((congrArg (diagonal a b c).act
    (diagonal_act a' b' c' v)).trans ((diagonal_act a b c _).trans
      ((diagonal_act _ _ _ v).trans (V3.ext (F4.mul_assoc _ _ _) (F4.mul_assoc _ _ _)
        (F4.mul_assoc _ _ _))).symm)))

/-- The trace of the product of a column and a row is the value of the row on the column. -/
theorem trace_outer (p a : V3) : Eq (outer p a).trace (a.pair p) :=
  Eq.map₂ F4.add (Eq.map₂ F4.add (F4.mul_comm _ _) (F4.mul_comm _ _)) (F4.mul_comm _ _)

/-- Multiplying the product of a column and a row by a matrix on the right changes the row. -/
theorem outer_mul (p a : V3) (X : M3) : Eq ((outer p a).mul X) (outer p (rowMul a X)) :=
  ext_act (fun v => (mul_act _ _ v).trans ((outer_act _ _ _).trans
    ((outer_act _ _ v).trans (congrArg (fun t => V3.smul t p) (rowMul_pair a X v))).symm))

/-- The trace of a matrix times the product of a column and a row. -/
theorem trace_outer_mul (p a : V3) (X : M3) :
    Eq ((outer p a).mul X).trace (a.pair (X.act p)) :=
  (congrArg trace (outer_mul p a X)).trans ((trace_outer _ _).trans (rowMul_pair a X p))

/-- A vector is in the image of a matrix when it is the value of the matrix on some vector. -/
def InImage (X : M3) (v : V3) : Prop := Exists (fun u => Eq (X.act u) v)

/-- The image of a projection is the set of vectors it fixes. -/
theorem inImage_iff {X : M3} (h : Eq (X.mul X) X) (v : V3) : Iff (InImage X v) (Eq (X.act v) v) :=
  Iff.intro
    (fun hv => hv.elim (fun u hu => Eq.subst (motive := fun w => Eq (X.act w) w) hu
      ((mul_act X X u).symm.trans (congrArg (fun Y => act Y u) h))))
    (fun hv => Exists.intro v hv)

end M3
end Omega.F4Subspace
