/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Combinatorics.CycleDuality

/-!
Omega original.

Two rectangular matrix multiplication algorithms for the affine block algebra.
The extra row and column are indexed by none. The two algorithms share inputs
and recombine outputs, so the sums of tensors describe bilinear restrictions.
The one-dimensional case also admits a middle-coordinate split.
-/

noncomputable section

@[expose] public section

namespace Omega.AffineBlock

open CycleDuality

/-- Matrix with prescribed row and column types. -/
abbrev Matrix (I J : Type) := I → J → Int

/-- Sum over a finite inner dimension. -/
def sum (n : Nat) : (Fin n → Int) → Int :=
  Nat.rec (motive := fun k => (Fin k → Int) → Int) (fun _ => Int.zero)
    (fun k recSum f => (f (hd k)).add (recSum (tail f))) n

variable {n : Nat} {I J : Type}

/-- Ordinary rectangular matrix multiplication. -/
def mm (a : Matrix I (Fin n)) (b : Matrix (Fin n) J) : Matrix I J :=
  fun i j => sum n fun k => (a i k).mul (b k j)

/-- Append one inner coordinate, isolating its product in the sum. -/
def extended (a : Matrix I (Option (Fin n))) (b : Matrix (Option (Fin n)) J) : Matrix I J :=
  fun i j => (sum n fun k => (a i (.some k)).mul (b (.some k) j)).add
    ((a i .none).mul (b .none j))

/-- An n by n matrix, a translation column and a scalar. -/
structure Block (n : Nat) where
  linear : Matrix (Fin n) (Fin n)
  column : Fin n → Int
  scalar : Int

/-- Append the translation column. -/
def top (p : Block n) : Matrix (Fin n) (Option (Fin n)) :=
  fun i => Option.rec (p.column i) (p.linear i)

/-- Append the scalar below the translation column. -/
def last (p : Block n) : Option (Fin n) → Int := Option.rec p.scalar p.column

/-- Product in the upper triangular block algebra. -/
def product (p q : Block n) : Block n :=
  ⟨mm p.linear q.linear,
    fun i => (sum n fun k => (p.linear i k).mul (q.column k)).add
      ((p.column i).mul q.scalar), p.scalar.mul q.scalar⟩

/-- A product with inner dimension one. -/
def outer (u : I → Int) (a : Int) := fun i => (u i).mul a

/-- Reassemble a rectangular product and the independently scaled final column. -/
def joinColumn (a : Matrix (Fin n) (Option (Fin n))) (b : Option (Fin n) → Int) :
    Block n :=
  ⟨fun i j => a i (.some j), fun i => (a i .none).add (b (.some i)), b .none⟩

/-- The sizes are ⟨n,n,n+1⟩ and ⟨n+1,1,1⟩. -/
theorem columnSplit (p q : Block n) :
    Eq (product p q) (joinColumn (mm p.linear (top q)) (outer (last p) q.scalar)) := rfl

/-- Reassemble a rectangular product and the independent corner scalar. -/
def joinScalar (a : Matrix (Fin n) (Option (Fin n))) (b : Int) : Block n :=
  ⟨fun i j => a i (.some j), fun i => a i .none, b⟩

/-- Embed a block in the full square matrix. -/
def square (p : Block n) : Matrix (Option (Fin n)) (Option (Fin n)) :=
  Option.rec (Option.rec p.scalar (fun _ => Int.zero)) (top p)

private theorem sumZero (n : Nat) (f : Fin n → Int) (h : ∀ i, Eq (f i) Int.zero) :
    Eq (sum n f) Int.zero :=
  Nat.rec (motive := fun k => ∀ g : Fin k → Int, (∀ i, Eq (g i) Int.zero) →
      Eq (sum k g) Int.zero)
    (fun _ _ => rfl) (fun k ih g e =>
      Eq.map₂ Int.add (e (hd k)) (ih (tail g) (fun i => e i.succ))) n f h

/-- Entrywise block multiplication agrees with the ambient matrix product. -/
theorem squareProduct (p q : Block n) (i j : Option (Fin n)) :
    Eq (square (product p q) i j) (extended (square p) (square q) i j) :=
  have bottom (t : Option (Fin n)) :
      Eq (extended (square p) (square q) .none t) (p.scalar.mul (square q .none t)) :=
    (congrArg (fun z => Int.add z (p.scalar.mul (square q .none t)))
      (sumZero n (fun k => Int.zero.mul (square q (.some k) t))
        (fun _ => Int.zero_mul _))).trans (Int.zero_add _)
  Option.rec (motive := fun r => Eq (square (product p q) r j)
      (extended (square p) (square q) r j))
    (Option.rec (motive := fun s => Eq (square (product p q) .none s)
        (extended (square p) (square q) .none s))
      (bottom .none).symm (fun k => ((bottom (.some k)).trans (Int.mul_zero _)).symm) j)
    (fun k => Option.rec (motive := fun s => Eq (square (product p q) (.some k) s)
        (extended (square p) (square q) (.some k) s))
      rfl (fun l => ((congrArg (mm p.linear q.linear k l).add (Int.mul_zero (p.column k))).trans
        (Int.add_zero _)).symm) j) i

/-- The sizes are ⟨n,n+1,n+1⟩ and ⟨1,1,1⟩. Equality of entries
avoids any requirement of function extensionality. -/
theorem rowSplit (p q : Block n) (i j : Option (Fin n)) :
    Eq (square (product p q) i j)
      (square (joinScalar (extended (top p) (square q)) (p.scalar.mul q.scalar)) i j) :=
  Option.rec (motive := fun r => Eq (square (product p q) r j)
      (square (joinScalar (extended (top p) (square q)) (p.scalar.mul q.scalar)) r j))
    rfl (fun k => Option.rec (motive := fun s => Eq (square (product p q) (.some k) s)
        (square (joinScalar (extended (top p) (square q)) (p.scalar.mul q.scalar)) (.some k) s))
      (squareProduct p q (.some k) .none) (fun l => squareProduct p q (.some k) (.some l)) j) i

/-- The three-dimensional affine block algebra. -/
abbrev Aff3 := Block 3

/-- Both rectangular decompositions at dimension three. -/
theorem aff3 (p q : Aff3) (i j : Option (Fin 3)) :
    And (Eq (product p q) (joinColumn (mm p.linear (top q)) (outer (last p) q.scalar)))
      (Eq (square (product p q) i j)
        (square (joinScalar (extended (top p) (square q)) (p.scalar.mul q.scalar)) i j)) :=
  ⟨columnSplit _ _, rowSplit _ _ _ _⟩

/-- The three independent entries of a two by two upper triangular matrix. -/
structure UT2 where
  a : Int
  b : Int
  c : Int

namespace UT2

/-- Product in coordinates (11,12,22). -/
def mul (p q : UT2) : UT2 := ⟨p.a.mul q.a, (p.a.mul q.b).add (p.b.mul q.c), p.c.mul q.c⟩

/-- Extract coordinates at dimension one. -/
def read (p : Block 1) : UT2 := ⟨p.linear (hd 0) (hd 0), p.column (hd 0), p.scalar⟩

/-- The coordinate product is the block product at n = 1. -/
theorem readProduct (p q : Block 1) :
    Eq (read (product p q)) ((read p).mul (read q)) :=
  Eq.map₂ (fun x y => mk x y (p.scalar.mul q.scalar)) (Int.add_zero _)
    (congrArg (fun x => Int.add x ((read p).b.mul q.scalar)) (Int.add_zero _))

/-- The two scalar-vector products have sizes ⟨1,1,2⟩ and ⟨2,1,1⟩. -/
theorem twoPairs (p q : UT2) :
    let left := Prod.mk (p.a.mul q.a) (p.a.mul q.b)
    let right := Prod.mk (p.b.mul q.c) (p.c.mul q.c)
    Eq (p.mul q) ⟨left.fst, left.snd.add right.fst, right.snd⟩ := rfl

/-- Two diagonal products and a length-two inner product. -/
theorem middleSplit (p q : UT2) :
    let diag := Prod.mk (p.a.mul q.a) (p.c.mul q.c)
    let inner := (p.a.mul q.b).add (p.b.mul q.c)
    Eq (p.mul q) ⟨diag.fst, inner, diag.snd⟩ := rfl

/-- Matrix units. -/
def e11 : UT2 := ⟨Int.one, Int.zero, Int.zero⟩

/-- Off-diagonal unit. -/
def e12 : UT2 := ⟨Int.zero, Int.one, Int.zero⟩

/-- Lower diagonal unit. -/
def e22 : UT2 := ⟨Int.zero, Int.zero, Int.one⟩

/-- Identity matrix. -/
def unit : UT2 := ⟨Int.one, Int.zero, Int.one⟩

/-- Addition of coordinates. -/
def plus (p q : UT2) : UT2 := ⟨p.a.add q.a, p.b.add q.b, p.c.add q.c⟩

/-- Pure tensor contribution to a bilinear product. -/
def term (f g : UT2 → Int) (e p q : UT2) : UT2 :=
  let t := (f p).mul (g q)
  ⟨t.mul e.a, t.mul e.b, t.mul e.c⟩

private theorem pure (x : Int) :
    And (Eq (mk (x.mul Int.one) (x.mul Int.zero) (x.mul Int.zero)) ⟨x, Int.zero, Int.zero⟩)
      (And (Eq (mk (x.mul Int.zero) (x.mul Int.one) (x.mul Int.zero)) ⟨Int.zero, x, Int.zero⟩)
        (Eq (mk (x.mul Int.zero) (x.mul Int.zero) (x.mul Int.one)) ⟨Int.zero, Int.zero, x⟩)) :=
  have ext {a b c d e f : Int} (u : Eq a d) (v : Eq b e) (w : Eq c f) :
      Eq (mk a b c) (mk d e f) :=
    (Eq.map₂ (fun x y => mk x y c) u v).trans (congrArg (mk d e) w)
  ⟨ext (Int.mul_one _) (Int.mul_zero _) (Int.mul_zero _),
    ext (Int.mul_zero _) (Int.mul_one _) (Int.mul_zero _),
    ext (Int.mul_zero _) (Int.mul_zero _) (Int.mul_one _)⟩

/-- Explicit rank at most four by a sum of coordinate tensors. -/
theorem rankFour (p q : UT2) :
    Eq (((term a a e11 p q).plus (term a b e12 p q)).plus
      ((term b c e12 p q).plus (term c c e22 p q))) (p.mul q) :=
  have join (x y z t : Int) :
      Eq (((mk x Int.zero Int.zero).plus ⟨Int.zero, y, Int.zero⟩).plus
        ((mk Int.zero z Int.zero).plus ⟨Int.zero, Int.zero, t⟩)) (mk x (y.add z) t) :=
    (Eq.map₂ plus
      (Eq.map₂ (fun i j => mk i j Int.zero) (Int.add_zero x) (Int.zero_add y))
      (Eq.map₂ (mk Int.zero) (Int.add_zero z) (Int.zero_add t))).trans
        ((Eq.map₂ (fun i j => mk i (y.add z) j) (Int.add_zero x) (Int.zero_add t)))
  (Eq.map₂ plus (Eq.map₂ plus (pure (p.a.mul q.a)).left (pure (p.a.mul q.b)).right.left)
    (Eq.map₂ plus (pure (p.b.mul q.c)).right.left (pure (p.c.mul q.c)).right.right)).trans
      (join _ _ _ _)

/-- The identity slice is the identity on all three coordinates. -/
theorem leftUnit (p : UT2) : Eq (unit.mul p) p :=
  (Eq.map₂ (fun i j => mk i j (Int.one.mul p.c)) (Int.one_mul p.a)
    ((Eq.map₂ Int.add (Int.one_mul p.b) (Int.zero_mul p.c)).trans (Int.add_zero _))).trans
      (congrArg (mk p.a p.b) (Int.one_mul p.c))

/-- The opposite input flattening also has an identity minor. -/
theorem rightUnit (p : UT2) : Eq (p.mul unit) p :=
  (Eq.map₂ (fun i j => mk i j (p.c.mul Int.one)) (Int.mul_one p.a)
    ((Eq.map₂ Int.add (Int.mul_zero p.a) (Int.mul_one p.b)).trans (Int.zero_add _))).trans
      (congrArg (mk p.a p.b) (Int.mul_one p.c))

/-- The input flattenings admit left inverses by evaluation at the unit.
The output flattening hits the entire three-coordinate space. -/
theorem flattenings :
    And (∀ p q : UT2, (∀ x, Eq (p.mul x) (q.mul x)) → Eq p q)
      (And (∀ p q : UT2, (∀ x : UT2, Eq (x.mul p) (x.mul q)) → Eq p q)
        (∀ p : UT2, Exists fun x => Exists fun y => Eq (mul x y) p)) :=
  ⟨fun p q h => (rightUnit p).symm.trans ((h unit).trans (rightUnit q)),
    fun p q h => (leftUnit p).symm.trans ((h unit).trans (leftUnit q)),
    fun p => ⟨unit, p, leftUnit p⟩⟩

/-- The normalized left slices violate the commutativity equations,
as witnessed on the identity by the (1,2) entry. -/
theorem noncommuting :
    And (∀ p, Eq (unit.mul p) p)
      (Not (Eq (e11.mul (e12.mul unit)) (e12.mul (e11.mul unit)))) :=
  ⟨leftUnit, fun h => Int.ofNat_succ_ne_zero 0 (congrArg b h)⟩

end UT2
end Omega.AffineBlock
