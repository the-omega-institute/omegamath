/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaInit.Data.List.Lemmas
public import OmegaMath.Algebra.BigOperators.RangeRing
public import OmegaMath.Arithmetic.NonnegativityCertificate

/-!
Omega original.

Fewer integer rows than variables have a common nonzero integer solution. The proof eliminates the
first variable without fractions, so no determinant or rank is needed.
-/

noncomputable section

@[expose] public section

namespace Omega.IntegerKernel

open Geometry.BargmannGram.Polynomial (Expr)

/-- The product of an integer row with a vector in the first `n` positions. -/
def dot (row vector : Nat → Int) (n : Nat) : Int :=
  sumRange Int.zero Int.add (fun i => (row i).mul (vector i)) n

/-- The product splits into the first position and the remaining ones. -/
theorem dot_succ (r z : Nat → Int) (n : Nat) :
    Eq (dot r z n.succ) (((r 0).mul (z 0)).add (dot (fun i => r i.succ) (fun i => z i.succ) n)) :=
  let env := fun (n : Nat) (rest : Int) => NonnegativityCertificate.values
    (.cons ((r 0).mul (z 0)) (.cons rest (.cons ((r n.succ).mul (z n.succ)) .nil)))
  Nat.rec (motive := fun n => Eq (dot r z n.succ)
      (((r 0).mul (z 0)).add (dot (fun i => r i.succ) (fun i => z i.succ) n)))
    (Int.add_comm Int.zero ((r 0).mul (z 0)))
    (fun n ih => (congrArg (fun t : Int => t.add ((r n.succ).mul (z n.succ))) ih).trans
      (Expr.certify (env n (dot (fun i => r i.succ) (fun i => z i.succ) n))
        (((Expr.var 0).add (.var 1)).add (.var 2)) ((Expr.var 0).add ((Expr.var 1).add (.var 2)))
        rfl)) n

/-- The product with the zero vector is zero. -/
theorem dot_zero (r : Nat → Int) (n : Nat) : Eq (dot r (fun _ => Int.zero) n) Int.zero :=
  Nat.rec (motive := fun n => Eq (dot r (fun _ => Int.zero) n) Int.zero) rfl
    (fun n ih => Eq.map₂ Int.add ih (Int.mul_zero (r n))) n

/-- A common factor of the vector can be taken out of the product. -/
theorem dot_scale (r z : Nat → Int) (a : Int) (n : Nat) :
    Eq (dot r (fun i => a.mul (z i)) n) (a.mul (dot r z n)) :=
  let x := Expr.var
  Nat.rec (motive := fun n => Eq (dot r (fun i => a.mul (z i)) n) (a.mul (dot r z n)))
    (Int.mul_zero a).symm
    (fun n ih => (congrArg (fun t : Int => t.add ((r n).mul (a.mul (z n)))) ih).trans
      (Expr.certify (NonnegativityCertificate.values (.cons a (.cons (dot r z n) (.cons (r n)
          (.cons (z n) .nil))))) (((x 0).mul (x 1)).add ((x 2).mul ((x 0).mul (x 3))))
        ((x 0).mul ((x 1).add ((x 2).mul (x 3)))) rfl)) n

/-- The row without its first entry, after eliminating that entry with a pivot row. -/
def eliminate (pivot row : Nat → Int) : Nat → Int :=
  fun i => ((pivot 0).mul (row i.succ)).sub ((row 0).mul (pivot i.succ))

/-- The product of an eliminated row is the matching combination of the two products. -/
theorem dot_eliminate (p r z : Nat → Int) (n : Nat) :
    Eq (dot (eliminate p r) z n) (((p 0).mul (dot (fun i => r i.succ) z n)).sub
      ((r 0).mul (dot (fun i => p i.succ) z n))) :=
  let x := Expr.var
  Nat.rec (motive := fun n => Eq (dot (eliminate p r) z n)
      (((p 0).mul (dot (fun i => r i.succ) z n)).sub ((r 0).mul (dot (fun i => p i.succ) z n))))
    (Expr.certify (NonnegativityCertificate.values (.cons (p 0) (.cons (r 0) .nil)))
      (.const Int.zero)
      (((x 0).mul (.const Int.zero)).sub ((x 1).mul (.const Int.zero))) rfl)
    (fun n ih => (congrArg (fun t : Int => t.add ((eliminate p r n).mul (z n))) ih).trans
      (Expr.certify (NonnegativityCertificate.values (.cons (p 0) (.cons (r 0)
          (.cons (dot (fun i => r i.succ) z n) (.cons (dot (fun i => p i.succ) z n)
            (.cons (r n.succ) (.cons (p n.succ) (.cons (z n) .nil))))))))
        ((((x 0).mul (x 2)).sub ((x 1).mul (x 3))).add
          ((((x 0).mul (x 4)).sub ((x 1).mul (x 5))).mul (x 6)))
        (((x 0).mul ((x 2).add ((x 4).mul (x 6)))).sub
          ((x 1).mul ((x 3).add ((x 5).mul (x 6))))) rfl)) n

private theorem mem_cases {a b : Nat → Int} {l : List (Nat → Int)}
    (h : List.Mem a (.cons b l)) : Or (Eq a b) (List.Mem a l) := List.mem_cons.mp h

private theorem zero_or_ne (a : Int) : Or (Eq a Int.zero) (Not (Eq a Int.zero)) :=
  Int.rec (motive := fun a => Or (Eq a Int.zero) (Not (Eq a Int.zero)))
    (Nat.rec (motive := fun n => Or (Eq (Int.ofNat n) Int.zero) (Not (Eq (Int.ofNat n) Int.zero)))
      (Or.inl rfl) (fun k _ => Or.inr (Int.ofNat_succ_ne_zero k)))
    (fun k => Or.inr (Int.negSucc_ne_zero k)) a

/-- Either every row starts with zero, or a pivot row can be taken out of the list. -/
private theorem pivot_or_zero (rows : List (Nat → Int)) :
    Or (∀ r, List.Mem r rows → Eq (r 0) Int.zero)
      (Exists (fun p : Nat → Int => Exists (fun rest : List (Nat → Int) =>
        And (Not (Eq (p 0) Int.zero)) (And (Eq rest.length.succ rows.length)
          (∀ r, List.Mem r rows → Or (Eq r p) (List.Mem r rest)))))) :=
  List.rec (motive := fun rows => Or (∀ r, List.Mem r rows → Eq (r 0) Int.zero)
      (Exists (fun p : Nat → Int => Exists (fun rest : List (Nat → Int) =>
        And (Not (Eq (p 0) Int.zero)) (And (Eq rest.length.succ rows.length)
          (∀ r, List.Mem r rows → Or (Eq r p) (List.Mem r rest)))))))
    (Or.inl (fun _ h => False.elim (List.not_mem_nil h)))
    (fun a l ih => (zero_or_ne (a 0)).elim
      (fun zero => ih.elim
        (fun all =>
          have starts : ∀ r, List.Mem r (.cons a l) → Eq (r 0) Int.zero := fun r h =>
            (mem_cases h).elim (fun e => (congrArg (fun r : Nat → Int => r 0) e).trans zero)
              (all r)
          Or.inl starts)
        (fun ⟨p, rest, ne, length, covers⟩ => Or.inr ⟨p, .cons a rest, ne,
          congrArg Nat.succ length, fun r h => (mem_cases h).elim
            (fun e => Or.inr (Eq.subst (motive := fun b => List.Mem r (.cons b rest)) e (.head _)))
            (fun h => (covers r h).elim Or.inl (fun h => Or.inr (.tail _ h)))⟩))
      (fun ne => Or.inr ⟨a, l, ne, rfl, fun _ h => mem_cases h⟩)) rows

/-- A list of fewer than `n` integer rows has a common integer solution that is nonzero in one of
the first `n` positions. -/
theorem exists_nonzero_solution (n : Nat) : ∀ rows : List (Nat → Int), rows.length.lt n →
    Exists (fun z : Nat → Int => And (Exists (fun i => And (i.lt n) (Not (Eq (z i) Int.zero))))
      (∀ r, List.Mem r rows → Eq (dot r z n) Int.zero)) :=
  Nat.rec (motive := fun n => ∀ rows : List (Nat → Int), rows.length.lt n →
      Exists (fun z : Nat → Int => And (Exists (fun i => And (i.lt n) (Not (Eq (z i) Int.zero))))
        (∀ r, List.Mem r rows → Eq (dot r z n) Int.zero)))
    (fun _ h => False.elim (Nat.not_succ_le_zero _ h))
    (fun n ih rows short => (pivot_or_zero rows).elim
      (fun all =>
        ⟨Nat.rec Int.one (fun _ _ => Int.zero), ⟨0, Nat.succ_le_succ (Nat.zero_le n),
          Int.ofNat_succ_ne_zero 0⟩, fun r h =>
          (dot_succ r (Nat.rec Int.one (fun _ _ => Int.zero)) n).trans
            (Eq.map₂ Int.add ((congrArg (fun t : Int => t.mul Int.one) (all r h)).trans rfl)
              (dot_zero (fun i => r i.succ) n))⟩)
      (fun ⟨p, rest, ne, length, covers⟩ =>
        have shorter : (List.map (eliminate p) rest).length.lt n :=
          Eq.subst (motive := fun k => Nat.lt k n) (List.length_map (as := rest) (eliminate p)).symm
            (Nat.le_of_succ_le_succ (Eq.subst (motive := fun k => Nat.lt k n.succ) length.symm
              short))
        match ih (List.map (eliminate p) rest) shorter with
        | ⟨w, ⟨i, below, nonzero⟩, solves⟩ =>
          let q := dot (fun i => p i.succ) w n
          let z : Nat → Int := Nat.rec q.neg (fun i _ => (p 0).mul (w i))
          have scale : ∀ r : Nat → Int, Eq (dot r z n.succ)
              (((r 0).mul q.neg).add ((p 0).mul (dot (fun i => r i.succ) w n))) := fun r =>
            (dot_succ r z n).trans (congrArg ((r 0).mul q.neg).add
              (dot_scale (fun i => r i.succ) w (p 0) n))
          let x := Expr.var
          let env := fun r : Nat → Int => NonnegativityCertificate.values (.cons (p 0) (.cons (r 0)
            (.cons (dot (fun i => r i.succ) w n) (.cons q .nil))))
          ⟨z, ⟨i.succ, Nat.succ_le_succ below, Int.mul_ne_zero ne nonzero⟩, fun r h =>
            (covers r h).elim
              (fun same => Eq.subst (motive := fun r => Eq (dot r z n.succ) Int.zero) same.symm
                ((scale p).trans (Expr.certify (env p)
                  (((x 0).mul (x 3).neg).add ((x 0).mul (x 3))) (.const Int.zero) rfl)))
              (fun h => (scale r).trans ((Expr.certify (env r)
                (((x 1).mul (x 3).neg).add ((x 0).mul (x 2)))
                (((x 0).mul (x 2)).sub ((x 1).mul (x 3))) rfl).trans
                  ((dot_eliminate p r w n).symm.trans
                    (solves _ (List.mem_map_of_mem h)))))⟩)) n

end Omega.IntegerKernel
