/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Eigenvector
public import OmegaMath.Algebra.Semiring.Polynomial.Degree

/-!
Omega original.

Linear equations over a commutative ring without zero divisors in which every element is zero or
not. No division and no Boolean test for zero is needed: the determinant of a square matrix vanishes
if and only if the matrix sends a vector with a nonzero entry to zero, and the roots of the
characteristic polynomial are the elements that have an eigenvector.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open RangeMatrix (identity)
open Polynomial (Expr Variables)
open CoeffList (eval)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

private def x (i : Nat) : Expr := .var i

/-- The combination `p c * w - w c * p`, whose entry in the column `c` is zero. -/
def crossRow (c : Nat) (p w : Nat → A) : Nat → A := combination r (p c) w (r.neg (w c)) p

/-- A row with a nonzero entry in the column `c`, the other rows, and the passage from the
determinant of all rows to that of the combined rows. -/
structure IsCrossPivot (c : Nat) (l : List (Nat → A)) (p : Nat → A) (rest : List (Nat → A)) :
    Prop where
  ne_zero : Not (r.eqv (p c) r.zero)
  rows : ∀ Q : (Nat → A) → Prop, Q p → Every Q rest → Every Q l
  length : Eq l.length rest.length.succ
  expand : ∀ g : List (Nat → A) → A, Form r g → r.eqv (expand r c g l) r.zero →
    r.eqv (g (each (crossRow r c p) rest)) r.zero

variable {r} (law : r.Laws)
include law

private theorem crossRow_column (c : Nat) (p w : Nat → A) :
    r.eqv (crossRow r c p w c) r.zero :=
  Polynomial.prove r law (.cons (p c) (.cons (w c) (.nil r)))
    (((x 0).mul (x 1)).add ((x 1).neg.mul (x 0))) .zero rfl

/-- A form that vanishes whenever the row `p` occurs, and that vanishes at a list of rows, vanishes
at the combined rows. -/
private theorem cross_rows (c : Nat) (p : Nat → A) (l : List (Nat → A))
    {g : List (Nat → A) → A} (h : Form r g) (kills : Kills r p g) (zero : r.eqv (g l) r.zero) :
    r.eqv (g (each (crossRow r c p) l)) r.zero :=
  List.rec (motive := fun l => ∀ g : List (Nat → A) → A, Form r g → Kills r p g →
      r.eqv (g l) r.zero → r.eqv (g (each (crossRow r c p) l)) r.zero) (fun _ _ _ zero => zero)
    (fun w l ih _ h kills zero =>
      let rest := each (crossRow r c p) l
      law.trans (h.linear .nil (p c) w (r.neg (w c)) p rest)
        (law.trans (law.add_congr
            (law.mul_congr (law.refl _) (ih _ (h.cons r w) (fun q => kills (.cons w q)) zero))
            (law.mul_congr (law.refl _) (kills .nil rest)))
          (Polynomial.prove r law (.cons (p c) (.cons (w c) (.nil r)))
            (((x 0).mul .zero).add ((x 1).neg.mul .zero)) .zero rfl))) l g h kills zero

private theorem expand_crossed (c : Nat) (p : Nat → A) (l : List (Nat → A))
    (g : List (Nat → A) → A) : r.eqv (expand r c g (each (crossRow r c p) l)) r.zero :=
  List.rec (motive := fun l => ∀ g : List (Nat → A) → A,
      r.eqv (expand r c g (each (crossRow r c p) l)) r.zero) (fun _ => law.refl _)
    (fun w l ih g => law.trans
      (law.sub_congr (law.mul_congr (crossRow_column law c p w) (law.refl _)) (ih _))
      (Polynomial.prove r law (.cons (g (each (crossRow r c p) l)) (.nil r))
        ((Expr.zero.mul (x 0)).sub .zero) .zero rfl)) l g

/-- Either a whole column of the listed rows is zero, or a pivot row exists. -/
theorem zero_column_or_pivot (dec : r.DecidableZero) (domain : r.toCommSemiringOps.NoZeroDivisors)
    (c : Nat) (l : List (Nat → A)) :
    Or (Every (fun v => r.eqv (v c) r.zero) l)
      (Exists fun p => Exists fun rest => IsCrossPivot r c l p rest) :=
  List.rec (motive := fun l => Or (Every (fun v => r.eqv (v c) r.zero) l)
      (Exists fun p => Exists fun rest => IsCrossPivot r c l p rest)) (Or.inl True.intro)
    (fun v l ih => (dec (v c)).elim
      (fun zero => ih.elim (fun h => Or.inl ⟨zero, h⟩) (fun ⟨p, rest, h⟩ =>
        Or.inr ⟨p, .cons v rest, h.ne_zero,
          fun Q head tail => ⟨tail.left, h.rows Q head tail.right⟩,
          congrArg Nat.succ h.length, fun g form e =>
            let E := expand r c (fun k => g (.cons v k)) l
            let others := each (crossRow r c p) rest
            have inner : r.eqv E r.zero := law.trans
              (Polynomial.prove r law (.cons (g l) (.cons E (.nil r))) (x 1)
                ((Expr.zero.mul (x 0)).sub ((Expr.zero.mul (x 0)).sub (x 1))) rfl)
              (law.trans (law.sub_congr (law.refl _) (law.trans (law.sub_congr (law.mul_congr
                  (law.symm zero) (law.refl _)) (law.refl E)) e))
                (Polynomial.prove r law (.cons (g l) (.nil r)) ((Expr.zero.mul (x 0)).sub .zero)
                  .zero rfl))
            law.trans (form.linear .nil (p c) v (r.neg (v c)) p others)
              (law.trans (law.add_congr (law.mul_congr (law.refl _)
                  (h.expand (fun k => g (.cons v k)) (form.cons r v) inner))
                  (law.mul_congr (law.neg_congr zero) (law.refl _)))
                (Polynomial.prove r law (.cons (p c) (.cons (g (.cons p others)) (.nil r)))
                  (((x 0).mul .zero).add (Expr.zero.neg.mul (x 1))) .zero rfl))⟩))
      (fun pivot => Or.inr ⟨v, l, pivot, fun _ head tail => ⟨head, tail⟩, rfl, fun g form e =>
        have h := form.expand r law c
        have crossed := cross_rows law c v l (h.cons r v) (h.kills r law v) e
        have product : r.eqv (r.mul (v c) (g (each (crossRow r c v) l))) r.zero :=
          law.trans (law.trans (Polynomial.prove r law
              (.cons (r.mul (v c) (g (each (crossRow r c v) l))) (.nil r)) (x 0)
              ((x 0).sub .zero) rfl)
            (law.sub_congr (law.refl _) (law.symm (expand_crossed law c v l _)))) crossed
        (domain product).elim (fun z => False.elim (pivot z)) (fun z => z)⟩)) l

/-- Over a commutative ring without zero divisors in which every element is zero or not, at most `n`
linear equations in `n` unknowns whose determinant vanishes have a solution with a nonzero entry. -/
theorem exists_solution (dec : r.DecidableZero) (domain : r.toCommSemiringOps.NoZeroDivisors)
    (one : Not (r.eqv r.one r.zero)) (n c : Nat) (l : List (Nat → A)) (few : Nat.le l.length n)
    (zero : r.eqv (minor r n c l) r.zero) :
    Exists fun z : Nat → A =>
      And (Exists fun j => And (And (Nat.le c j) (Nat.lt j (c.add n))) (Not (r.eqv (z j) r.zero)))
        (Every (fun w => r.eqv (sumFrom r n c (fun j => r.mul (w j) (z j))) r.zero) l) :=
  let Claim := fun n c (l : List (Nat → A)) => Exists fun z : Nat → A =>
      And (Exists fun j => And (And (Nat.le c j) (Nat.lt j (c.add n))) (Not (r.eqv (z j) r.zero)))
        (Every (fun w => r.eqv (sumFrom r n c (fun j => r.mul (w j) (z j))) r.zero) l)
  Nat.rec (motive := fun n => ∀ c l, Nat.le l.length n → r.eqv (minor r n c l) r.zero →
      Claim n c l)
    (fun c l => List.casesOn (motive := fun l => Nat.le l.length Nat.zero →
        r.eqv (minor r Nat.zero c l) r.zero → Claim Nat.zero c l) l
      (fun _ zero => False.elim (one zero))
      (fun _ _ few _ => False.elim (Nat.not_succ_le_zero _ few)))
    (fun n ih c l few zero => (zero_column_or_pivot law dec domain c l).elim
      (fun h => ⟨identity r c, ⟨c, ⟨Nat.le_refl c,
          Nat.lt_add_of_pos_right (Nat.succ_pos n)⟩, fun e =>
          one (law.trans (law.symm (identity_self law c)) e)⟩,
        h.mono (fun w zero => law.trans
          (sumFrom_single law n.succ c c (fun j => r.mul (w j) (identity r c j)) (Nat.le_refl c)
            (Nat.lt_add_of_pos_right (Nat.succ_pos n))
              (fun _ ne => law.trans (law.mul_congr (law.refl _)
              (identity_ne law (fun e => ne e.symm))) (law.mul_zero _)))
          (law.trans (law.mul_congr zero (law.refl _)) (law.zero_mul _)))⟩)
      (fun ⟨p, rest, h⟩ =>
        let others := each (crossRow r c p) rest
        have shorter : Nat.le others.length n :=
          Eq.subst (motive := fun k => Nat.le k n) (length_each (crossRow r c p) rest).symm
            (Nat.le_of_succ_le_succ (Eq.subst (motive := fun k => Nat.le k n.succ) h.length few))
        let ⟨z, ⟨j, range, ne⟩, solved⟩ := ih c.succ others shorter
          (h.expand (minor r n c.succ) (minor_form r law n c.succ) zero)
        let S := fun w : Nat → A => sumFrom r n c.succ (fun j => r.mul (w j) (z j))
        let value := r.neg (S p)
        let v := replaceRow c value (fun j => r.mul (p c) (z j))
        have total : ∀ w : Nat → A, r.eqv (sumFrom r n.succ c (fun j => r.mul (w j) (v j)))
            (r.add (r.mul (w c) value) (r.mul (p c) (S w))) := fun w =>
          law.add_congr (law.mul_congr (law.refl _) (rel_of_eq law (replaceRow_self c value _)))
            (law.trans (sumFrom_congr law n c.succ _ (fun j => r.mul (p c) (r.mul (w j) (z j)))
                (fun j hj _ => law.trans (law.mul_congr (law.refl _) (rel_of_eq law
                    (replaceRow_ne value _ (fun e => Nat.lt_irrefl c
                      (Eq.subst (motive := Nat.lt c) e.symm hj)))))
                  (Polynomial.prove r law (.cons (w j) (.cons (p c) (.cons (z j) (.nil r))))
                    ((x 0).mul ((x 1).mul (x 2))) ((x 1).mul ((x 0).mul (x 2))) rfl)))
              (sum_mul n c.succ (p c) (fun j => r.mul (w j) (z j))))
        ⟨v, ⟨j, ⟨Nat.le_of_succ_le range.left,
          Nat.lt_of_lt_of_eq range.right (Nat.succ_add _ _)⟩, fun e =>
            (domain (law.trans (law.symm (rel_of_eq law (replaceRow_ne value _ (fun e' =>
              Nat.lt_irrefl c (Eq.subst (motive := Nat.lt c) e'.symm range.left))))) e)).elim
              (fun e => h.ne_zero e) (fun e => ne e)⟩,
          h.rows _ (law.trans (total p) (Polynomial.prove r law
              (.cons (p c) (.cons (S p) (.nil r)))
              (((x 0).mul (x 1).neg).add ((x 0).mul (x 1))) .zero rfl))
            ((Every.of_each (crossRow r c p) solved).mono (fun w e => law.trans (total w)
              (law.trans (Polynomial.prove r law (.cons (w c) (.cons (S p) (.cons (p c)
                  (.cons (S w) (.nil r))))) (((x 0).mul (x 1).neg).add ((x 2).mul (x 3)))
                  (((x 2).mul (x 3)).add ((x 0).neg.mul (x 1))) rfl)
                (law.trans (law.symm (sum_cross c p w z n c.succ)) e))))⟩)) n c l few zero
where
  length_each {B C : Type} (e : B → C) (l : List B) : Eq (each e l).length l.length :=
    List.rec (motive := fun l => Eq (each e l).length l.length) rfl
      (fun _ _ ih => congrArg Nat.succ ih) l
  sum_mul (n a : Nat) (b : A) (g : Nat → A) :
      r.eqv (sumFrom r n a (fun j => r.mul b (g j))) (r.mul b (sumFrom r n a g)) :=
    Nat.rec (motive := fun n => ∀ a, r.eqv (sumFrom r n a (fun j => r.mul b (g j)))
        (r.mul b (sumFrom r n a g))) (fun _ => law.symm (law.mul_zero b))
      (fun _ ih a => law.trans (law.add_congr (law.refl _) (ih a.succ))
        (law.symm (law.mul_add b _ _))) n a
  sum_cross (c : Nat) (p w z : Nat → A) (n a : Nat) :
      r.eqv (sumFrom r n a (fun j => r.mul (crossRow r c p w j) (z j)))
        (r.add (r.mul (p c) (sumFrom r n a (fun j => r.mul (w j) (z j))))
          (r.mul (r.neg (w c)) (sumFrom r n a (fun j => r.mul (p j) (z j))))) :=
    let S := fun (v : Nat → A) n a => sumFrom r n a (fun j => r.mul (v j) (z j))
    Nat.rec (motive := fun n => ∀ a, r.eqv (S (crossRow r c p w) n a)
        (r.add (r.mul (p c) (S w n a)) (r.mul (r.neg (w c)) (S p n a))))
      (fun _ => Polynomial.prove r law (.cons (p c) (.cons (w c) (.nil r))) .zero
        (((x 0).mul .zero).add ((x 1).neg.mul .zero)) rfl)
      (fun n ih a => law.trans (law.add_congr (law.refl _) (ih a.succ))
        (Polynomial.prove r law (.cons (p c) (.cons (w c) (.cons (w a) (.cons (p a) (.cons (z a)
            (.cons (S w n a.succ) (.cons (S p n a.succ) (.nil r))))))))
          ((((((x 0).mul (x 2)).add ((x 1).neg.mul (x 3))).mul (x 4))).add
            (((x 0).mul (x 5)).add ((x 1).neg.mul (x 6))))
          (((x 0).mul (((x 2).mul (x 4)).add (x 5))).add
            ((x 1).neg.mul (((x 3).mul (x 4)).add (x 6)))) rfl)) n a

/-- Over a commutative ring without zero divisors in which every element is zero or not, the
determinant of a square matrix vanishes if and only if the matrix sends some vector with a nonzero
entry to zero. -/
theorem det_eq_zero_iff_of_domain (dec : r.DecidableZero)
    (domain : r.toCommSemiringOps.NoZeroDivisors) (one : Not (r.eqv r.one r.zero)) (n : Nat)
    (m : Nat → Nat → A) : Iff (r.eqv (det r n m) r.zero)
      (Exists fun v => And (NonzeroBelow r n v) (SendsToZero r n m v)) :=
  Iff.intro
    (fun h =>
      let ⟨z, ⟨j, range, ne⟩, solved⟩ := exists_solution law dec domain one n Nat.zero
        (rowsFrom n Nat.zero m) (Eq.subst (motive := fun k => Nat.le k n)
          (length_rowsFrom n Nat.zero m).symm (Nat.le_refl n)) h
      ⟨z, ⟨j, Nat.lt_of_lt_of_eq range.right (Nat.zero_add _), ne⟩, fun i hi =>
        law.trans (law.symm (sumFrom_eq_sumRange law n (fun j => r.mul (m i j) (z j))))
          (solved.at_row n Nat.zero m i (Nat.zero_le i)
            (Nat.lt_of_lt_of_eq hi (Nat.zero_add _).symm))⟩)
    (fun ⟨_, ⟨_, hj, ne⟩, h⟩ => (domain (det_mul_of_sendsToZero law n m h hj)).elim
      (fun z => z) (fun z => False.elim (ne z)))

/-- Over a commutative ring without zero divisors in which every element is zero or not, the roots
of the characteristic polynomial of a matrix are the elements for which it has an eigenvector. -/
theorem eval_charpoly_eq_zero_iff_of_domain (dec : r.DecidableZero)
    (domain : r.toCommSemiringOps.NoZeroDivisors) (one : Not (r.eqv r.one r.zero)) (n : Nat)
    (m : Nat → Nat → A) (y : A) :
    Iff (r.eqv (eval r.toCommSemiringOps (charpoly r n m) y) r.zero)
      (Exists (IsEigenvector r n m y)) :=
  have e := eval_charpoly law n m y
  have k := det_eq_zero_iff_of_domain law dec domain one n (shifted r y m)
  Iff.intro
    (fun h =>
      let ⟨v, ne, zero⟩ := k.mp (law.trans (law.symm e) h)
      ⟨v, ne, (scalesBy_iff law n m y v).mpr zero⟩)
    (fun ⟨v, h⟩ => law.trans e (k.mpr ⟨v, h.nonzero, (scalesBy_iff law n m y v).mp h.scales⟩))

end Omega.Determinant
