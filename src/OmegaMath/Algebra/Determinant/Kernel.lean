/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Derivative
public import OmegaMath.Algebra.Determinant.Elimination

/-!
Omega original.

Over any commutative ring the determinant of a square matrix annihilates every vector that the
matrix sends to zero. Over a field with a Boolean test for zero the determinant vanishes if and only
if the matrix sends some nonzero vector to zero, and elimination computes such a vector.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open RangeMatrix (identity)
open Polynomial (Expr Variables)

private def x (i : Nat) : Expr := .var i

section Ring

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The matrix of size `n` sends the vector `v` to zero. -/
def SendsToZero (n : Nat) (m : Nat → Nat → A) (v : Nat → A) : Prop :=
  ∀ i, Nat.lt i n → r.eqv (RangeMatrix.dot r n (m i) v) r.zero

/-- Some entry of the vector with an index below `n` is not zero. -/
def NonzeroBelow (n : Nat) (v : Nat → A) : Prop :=
  Exists fun j => And (Nat.lt j n) (Not (r.eqv (v j) r.zero))

variable {r} (law : r.Laws)
include law

/-- Over every commutative ring, the product of the determinant with an entry of a vector is the
pairing of a row of the adjugate with the image of the vector. -/
theorem det_mul_eq_adjugate_dot (n : Nat) (m : Nat → Nat → A) (v : Nat → A) {j : Nat}
    (hj : Nat.lt j n) : r.eqv (r.mul (det r n m) (v j))
      (RangeMatrix.dot r n (adjugate r n m j) (fun i => RangeMatrix.dot r n (m i) v)) :=
  let R := r.toCommSemiringOps
  have lawR : R.Laws := law.toCommSemiringLaws
  let V : Nat → Nat → A := fun k _ => v k
  have left : r.eqv (RangeMatrix.product r n (RangeMatrix.product r n (adjugate r n m) m) V j j)
      (r.mul (det r n m) (v j)) :=
    law.trans (lawR.sum_congr n (fun k hk => law.mul_congr (adjugate_product law n m j hk)
        (law.refl (v k))))
      (law.trans (law.symm (sumFrom_eq_sumRange law n
          (fun k => r.mul (r.mul (det r n m) (identity r j k)) (v k))))
        (law.trans (sumFrom_single law n Nat.zero j _ (Nat.zero_le j)
          (Nat.lt_of_lt_of_eq hj (Nat.zero_add _).symm)
            (fun _ h => law.trans (law.mul_congr (law.trans (law.mul_congr (law.refl _)
              (identity_ne law (fun e => h e.symm))) (law.mul_zero _)) (law.refl _))
              (law.zero_mul _)))
          (law.mul_congr (law.trans (law.mul_congr (law.refl _) (identity_self law j))
            (law.mul_one _)) (law.refl _))))
  law.trans (law.symm left) (RangeMatrix.product_assoc r law n (adjugate r n m) m V j j)

/-- Over every commutative ring, if a square matrix sends a vector to zero, then the product of the
determinant with each entry of the vector is zero. -/
theorem det_mul_of_sendsToZero (n : Nat) (m : Nat → Nat → A) {v : Nat → A}
    (h : SendsToZero r n m v) {j : Nat} (hj : Nat.lt j n) :
    r.eqv (r.mul (det r n m) (v j)) r.zero :=
  law.trans (det_mul_eq_adjugate_dot law n m v hj)
    (law.toCommSemiringLaws.sum_eq_zero n (fun k hk =>
      law.trans (law.mul_congr (law.refl _) (h k hk)) (law.mul_zero _)))

/-- The determinant of a list of rows is zero when the number of rows differs from the number of
columns. -/
theorem minor_eq_zero_of_length (n c : Nat) (l : List (Nat → A)) (h : Not (Eq l.length n)) :
    r.eqv (minor r n c l) r.zero :=
  Nat.rec (motive := fun n => ∀ (c : Nat) (l : List (Nat → A)), Not (Eq l.length n) →
      r.eqv (minor r n c l) r.zero)
    (fun c l => List.casesOn (motive := fun l => Not (Eq l.length Nat.zero) →
        r.eqv (minor r Nat.zero c l) r.zero) l (fun h => False.elim (h rfl))
      (fun _ _ _ => law.refl _))
    (fun _ ih c l h => expand_zero r law c l _ (fun k e =>
      ih c.succ k (fun e' => h (e.symm.trans (congrArg Nat.succ e'))))) n c l h

end Ring

section Field

variable {A : Type} {relation : A → A → Prop} {f : FieldOps A relation}
variable (t : f.ring.toCommSemiringOps.ZeroTest) (law : f.Laws)
include law

private theorem sum_clearRow (c : Nat) (p w z : Nat → A) (n a : Nat) :
    f.ring.eqv (sumFrom f.ring n a (fun j => f.ring.mul (clearRow f t c p w j) (z j)))
      (f.ring.sub (sumFrom f.ring n a (fun j => f.ring.mul (w j) (z j)))
        (f.ring.mul (f.ring.mul (w c) (f.inv (p c)))
          (sumFrom f.ring n a (fun j => f.ring.mul (p j) (z j))))) :=
  let r := f.ring
  let lr := law.ring
  let b := r.mul (w c) (f.inv (p c))
  let S := fun (v : Nat → A) n a => sumFrom r n a (fun j => r.mul (v j) (z j))
  Nat.rec (motive := fun n => ∀ a, r.eqv (S (clearRow f t c p w) n a)
      (r.sub (S w n a) (r.mul b (S p n a))))
    (fun _ => Polynomial.prove r lr (.cons b (.nil r)) .zero (Expr.zero.sub ((x 0).mul .zero)) rfl)
    (fun n ih a => lr.trans
      (lr.add_congr (lr.mul_congr (t.reduce_eqv _) (lr.refl _)) (ih a.succ))
      (Polynomial.prove r lr (.cons b (.cons (w a) (.cons (p a) (.cons (z a)
          (.cons (S w n a.succ) (.cons (S p n a.succ) (.nil r)))))))
        ((((x 1).add ((x 0).neg.mul (x 2))).mul (x 3)).add ((x 4).sub ((x 0).mul (x 5))))
        ((((x 1).mul (x 3)).add (x 4)).sub ((x 0).mul (((x 2).mul (x 3)).add (x 5)))) rfl)) n a

private theorem sum_solution (c : Nat) (n : Nat) (w z : Nat → A) (value : A) :
    f.ring.eqv (sumFrom f.ring n.succ c (fun j => f.ring.mul (w j) (replaceRow c value z j)))
      (f.ring.add (f.ring.mul (w c) value)
        (sumFrom f.ring n c.succ (fun j => f.ring.mul (w j) (z j)))) :=
  let lr := law.ring
  lr.add_congr (lr.mul_congr (lr.refl _) (rel_of_eq lr (replaceRow_self c value z)))
    (sumFrom_congr lr n c.succ _ _ (fun _ hj _ => lr.mul_congr (lr.refl _)
      (rel_of_eq lr (replaceRow_ne value z (fun e => Nat.lt_irrefl c
        (Eq.subst (motive := Nat.lt c) e.symm hj))))))

/-- The computed vector solves every listed equation. -/
theorem solution_solves (n c : Nat) (l : List (Nat → A)) :
    Every (fun w => f.ring.eqv (sumFrom f.ring n c
      (fun j => f.ring.mul (w j) (solution f t n c l j))) f.ring.zero) l :=
  let r := f.ring
  let lr := law.ring
  let Q := fun n c (z w : Nat → A) => r.eqv (sumFrom r n c (fun j => r.mul (w j) (z j))) r.zero
  Nat.rec (motive := fun n => ∀ c l, Every (Q n c (solution f t n c l)) l)
    (fun c l => List.rec (motive := fun l => Every (Q Nat.zero c (fun _ => r.zero)) l) True.intro
      (fun _ _ ih => ⟨lr.refl _, ih⟩) l)
    (fun n ih c l =>
      let next := fun s : Prod (Nat → A) (List (Nat → A)) =>
        let z := solution f t n c.succ (each (clearRow f t c s.fst) s.snd)
        replaceRow c (r.neg (r.mul (f.inv (s.fst c))
          (sumFrom r n c.succ (fun j => r.mul (s.fst j) (z j))))) z
      Option.rec (motive := fun o =>
          Option.rec (motive := fun _ => Prop) (Every (fun v => r.eqv (v c) r.zero) l)
            (IsPivot f t c l) o →
          Every (Q n.succ c (Option.rec (motive := fun _ => Nat → A) (identity r c) next o)) l)
        (fun h => h.mono (fun w zero => lr.trans
          (sumFrom_single lr n.succ c c (fun j => r.mul (w j) (identity r c j)) (Nat.le_refl c)
            (Nat.lt_add_of_pos_right (Nat.succ_pos n))
              (fun _ ne => lr.trans (lr.mul_congr (lr.refl _)
              (identity_ne lr (fun e => ne e.symm))) (lr.mul_zero _)))
          (lr.trans (lr.mul_congr zero (lr.refl _)) (lr.zero_mul _))))
        (fun s h =>
          let p := s.fst
          let e := f.inv (p c)
          let rest := each (clearRow f t c p) s.snd
          let z := solution f t n c.succ rest
          let S := fun w : Nat → A => sumFrom r n c.succ (fun j => r.mul (w j) (z j))
          h.rows (Q n.succ c (next s))
            (lr.trans (sum_solution law c n p z _)
              (lr.trans (Polynomial.prove r lr (.cons (p c) (.cons e (.cons (S p) (.nil r))))
                  (((x 0).mul ((x 1).mul (x 2)).neg).add (x 2))
                  ((x 2).sub (((x 0).mul (x 1)).mul (x 2))) rfl)
                (lr.trans (lr.sub_congr (lr.refl _) (lr.trans
                  (lr.mul_congr (law.mul_inv h.ne_zero) (lr.refl _)) (lr.one_mul _)))
                  (lr.add_neg _))))
            ((Every.of_each (clearRow f t c p) (ih c.succ rest)).mono (fun w solved =>
              lr.trans (sum_solution law c n w z _)
                (lr.trans (Polynomial.prove r lr (.cons (w c) (.cons e (.cons (S p)
                    (.cons (S w) (.nil r)))))
                    (((x 0).mul ((x 1).mul (x 2)).neg).add (x 3))
                    ((x 3).sub (((x 0).mul (x 1)).mul (x 2))) rfl)
                  (lr.trans (lr.symm (sum_clearRow t law c p w z n c.succ)) solved)))))
        (splitPivot f t c l) (splitPivot_spec t law c l)) n c l

/-- If there are at most as many equations as unknowns and the determinant of the coefficients is
zero, the computed solution has a nonzero entry. -/
theorem solution_ne_zero (n c : Nat) (l : List (Nat → A)) (few : Nat.le l.length n)
    (zero : f.ring.eqv (minor f.ring n c l) f.ring.zero) :
    Exists fun j => And (And (Nat.le c j) (Nat.lt j (c.add n)))
      (Not (f.ring.eqv (solution f t n c l j) f.ring.zero)) :=
  let r := f.ring
  let lr := law.ring
  let Claim := fun n c (z : Nat → A) => Exists fun j =>
    And (And (Nat.le c j) (Nat.lt j (c.add n))) (Not (r.eqv (z j) r.zero))
  Nat.rec (motive := fun n => ∀ c l, Nat.le l.length n → r.eqv (minor r n c l) r.zero →
      Claim n c (solution f t n c l))
    (fun c l => List.casesOn (motive := fun l => Nat.le l.length Nat.zero →
        r.eqv (minor r Nat.zero c l) r.zero → Claim Nat.zero c (fun _ => r.zero)) l
      (fun _ zero => False.elim (law.one_ne_zero zero))
      (fun _ _ few _ => False.elim (Nat.not_succ_le_zero _ few)))
    (fun n ih c l few zero =>
      let next := fun s : Prod (Nat → A) (List (Nat → A)) =>
        let z := solution f t n c.succ (each (clearRow f t c s.fst) s.snd)
        replaceRow c (r.neg (r.mul (f.inv (s.fst c))
          (sumFrom r n c.succ (fun j => r.mul (s.fst j) (z j))))) z
      Option.rec (motive := fun o =>
          Option.rec (motive := fun _ => Prop) (Every (fun v => r.eqv (v c) r.zero) l)
            (IsPivot f t c l) o →
          Claim n.succ c (Option.rec (motive := fun _ => Nat → A) (identity r c) next o))
        (fun _ => ⟨c, ⟨Nat.le_refl c, Nat.lt_add_of_pos_right (Nat.succ_pos n)⟩, fun h =>
          law.one_ne_zero (lr.trans (lr.symm (identity_self lr c)) h)⟩)
        (fun s h =>
          let p := s.fst
          let rest := each (clearRow f t c p) s.snd
          let d := r.mul (p c) (minor r n c.succ rest)
          have vanish : r.eqv d r.zero :=
            (h.expand (minor r n c.succ) (minor_form r lr n c.succ)).elim
              (fun e => lr.trans (lr.symm e) zero)
              (fun e => lr.trans (lr.symm (lr.neg_neg d))
                (lr.trans (lr.neg_congr (lr.trans (lr.symm e) zero)) lr.neg_zero))
          have shorter : Nat.le rest.length n :=
            Eq.subst (motive := fun k => Nat.le k n) (length_each (clearRow f t c p) s.snd).symm
              (Nat.le_of_succ_le_succ (Eq.subst (motive := fun k => Nat.le k n.succ) h.length few))
          let ⟨j, range, ne⟩ := ih c.succ rest shorter (law.eq_zero_of_mul h.ne_zero vanish)
          ⟨j, ⟨Nat.le_of_succ_le range.left,
            Nat.lt_of_lt_of_eq range.right (Nat.succ_add _ _)⟩, fun e =>
            ne (lr.trans (rel_of_eq lr (replaceRow_ne _ _ (fun e' => Nat.lt_irrefl c
              (Eq.subst (motive := Nat.lt c) e'.symm range.left))).symm) e)⟩)
        (splitPivot f t c l) (splitPivot_spec t law c l)) n c l few zero
where
  length_each {B C : Type} (e : B → C) (l : List B) : Eq (each e l).length l.length :=
    List.rec (motive := fun l => Eq (each e l).length l.length) rfl
      (fun _ _ ih => congrArg Nat.succ ih) l

/-- Fewer linear equations than unknowns have a computed solution with a nonzero entry. -/
theorem solution_ne_zero_of_few (n c : Nat) (l : List (Nat → A)) (few : Nat.lt l.length n) :
    Exists fun j => And (And (Nat.le c j) (Nat.lt j (c.add n)))
      (Not (f.ring.eqv (solution f t n c l j) f.ring.zero)) :=
  solution_ne_zero t law n c l (Nat.le_of_succ_le few) (minor_eq_zero_of_length law.ring n c l
    (fun e => Nat.lt_irrefl n (Eq.subst (motive := fun k => Nat.lt k n) e few)))

variable (f) in
omit law in
/-- A vector that the matrix sends to zero, computed by elimination. -/
def kernelVector (n : Nat) (m : Nat → Nat → A) : Nat → A :=
  solution f t n Nat.zero (rowsFrom n Nat.zero m)

/-- The computed vector is sent to zero by the matrix, whatever its determinant is. -/
theorem kernelVector_sendsToZero (n : Nat) (m : Nat → Nat → A) :
    SendsToZero f.ring n m (kernelVector f t n m) := fun i hi =>
  law.ring.trans (law.ring.symm (sumFrom_eq_sumRange law.ring n
      (fun j => f.ring.mul (m i j) (kernelVector f t n m j))))
    ((solution_solves t law n Nat.zero (rowsFrom n Nat.zero m)).at_row n Nat.zero m i
      (Nat.zero_le i) (Nat.lt_of_lt_of_eq hi (Nat.zero_add _).symm))

/-- Over a field with a Boolean test for zero the determinant vanishes if and only if the computed
vector of the kernel has a nonzero entry. -/
theorem det_eq_zero_iff_kernelVector (n : Nat) (m : Nat → Nat → A) :
    Iff (f.ring.eqv (det f.ring n m) f.ring.zero)
      (NonzeroBelow f.ring n (kernelVector f t n m)) :=
  Iff.intro
    (fun h =>
      let ⟨j, range, ne⟩ := solution_ne_zero t law n Nat.zero (rowsFrom n Nat.zero m)
        (Eq.subst (motive := fun k => Nat.le k n) (length_rowsFrom n Nat.zero m).symm
          (Nat.le_refl n)) h
      ⟨j, Nat.lt_of_lt_of_eq range.right (Nat.zero_add _), ne⟩)
    (fun ⟨_, hj, ne⟩ => law.eq_zero_of_mul ne (law.ring.trans (law.ring.mul_comm _ _)
      (det_mul_of_sendsToZero law.ring n m (kernelVector_sendsToZero t law n m) hj)))

include t in
/-- Over a field with a Boolean test for zero the determinant of a square matrix vanishes if and
only if the matrix sends some vector with a nonzero entry to zero. -/
theorem det_eq_zero_iff (n : Nat) (m : Nat → Nat → A) :
    Iff (f.ring.eqv (det f.ring n m) f.ring.zero)
      (Exists fun v => And (NonzeroBelow f.ring n v) (SendsToZero f.ring n m v)) :=
  Iff.intro
    (fun h => ⟨kernelVector f t n m, (det_eq_zero_iff_kernelVector t law n m).mp h,
      kernelVector_sendsToZero t law n m⟩)
    (fun ⟨_, ⟨_, hj, ne⟩, h⟩ => law.eq_zero_of_mul ne (law.ring.trans (law.ring.mul_comm _ _)
      (det_mul_of_sendsToZero law.ring n m h hj)))

end Field

end Omega.Determinant
