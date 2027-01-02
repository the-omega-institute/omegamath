/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Adjugate
public import OmegaMath.Algebra.Semiring.Polynomial.Ring

/-!
Omega original.

A form at the rows of `X 1 + m`. Its coefficient of degree `k` is the sum of the values at the lists
in which `k` of the rows of `m` are replaced by the rows of the identity matrix with the same
indices. For the determinant these values are the principal minors of `m` on the other rows, written
as determinants with rows of the identity matrix.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open RangeMatrix (identity)
open Polynomial (Expr Variables)
open CoeffList (C X polyRing polyRingLaws coeff coeff_add coeff_mul coeff_smul)

/-- A map applied to the two values of a choice may be applied to the chosen value. -/
theorem pick_map {B D : Type} (e : B → D) (same other : B) (i j : Nat) :
    Eq (pick (e same) (e other) i j) (e (pick same other i j)) :=
  Nat.rec (motive := fun i => ∀ j : Nat,
      Eq (pick (e same) (e other) i j) (e (pick same other i j)))
    (fun j => Nat.casesOn (motive := fun j : Nat =>
        Eq (pick (e same) (e other) Nat.zero j) (e (pick same other Nat.zero j))) j rfl
      (fun _ => rfl))
    (fun i ih j => Nat.casesOn (motive := fun j : Nat =>
        Eq (pick (e same) (e other) i.succ j) (e (pick same other i.succ j))) j rfl
      (fun j => ih j)) i j

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

private def x (i : Nat) : Expr := .var i

/-- The sum of the values of `g` at the lists of the rows `a, …, a+n-1` of `m` in which `k` rows are
replaced by the rows of the identity matrix with the same indices. -/
def unitRowSum (n a k : Nat) (m : Nat → Nat → A) (g : List (Nat → A) → A) : A :=
  Nat.rec (motive := fun _ => Nat → Nat → (List (Nat → A) → A) → A)
    (fun _ k g => Nat.rec (motive := fun _ => A) (g .nil) (fun _ _ => r.zero) k)
    (fun _ next a k g => Nat.rec (motive := fun _ => A)
      (next a.succ Nat.zero (fun l => g (.cons (m a) l)))
      (fun k _ => r.add (next a.succ k (fun l => g (.cons (identity r a) l)))
        (next a.succ k.succ (fun l => g (.cons (m a) l)))) k) n a k g

variable {r} (law : r.Laws)
include law

omit law in
/-- Choices between related values are related. -/
theorem pick_congr {a a' b b' : A} (h : r.eqv a a') (h' : r.eqv b b') (i j : Nat) :
    r.eqv (pick a b i j) (pick a' b' i j) :=
  Nat.rec (motive := fun i => ∀ j : Nat, r.eqv (pick a b i j) (pick a' b' i j))
    (fun j => Nat.casesOn (motive := fun j : Nat =>
        r.eqv (pick a b Nat.zero j) (pick a' b' Nat.zero j)) j h (fun _ => h'))
    (fun i ih j => Nat.casesOn (motive := fun j : Nat =>
        r.eqv (pick a b i.succ j) (pick a' b' i.succ j)) j h' (fun j => ih j)) i j

/-- The entries of a multiple of the identity matrix. -/
theorem pick_eq_mul (b : A) (i j : Nat) :
    r.eqv (pick b r.zero i j) (r.mul b (identity r i j)) :=
  law.trans (pick_congr (law.symm (law.mul_one b)) (law.symm (law.mul_zero b)) i j)
    (rel_of_eq law (pick_map (r.mul b) r.one r.zero i j))

/-! ### Extreme numbers of unit rows -/

/-- Without unit rows there is a single list. -/
theorem unitRowSum_zero (n a : Nat) (m : Nat → Nat → A) (g : List (Nat → A) → A) :
    r.eqv (unitRowSum r n a Nat.zero m g) (g (rowsFrom n a m)) :=
  Nat.rec (motive := fun n => ∀ (a : Nat) (g : List (Nat → A) → A),
      r.eqv (unitRowSum r n a Nat.zero m g) (g (rowsFrom n a m))) (fun _ _ => law.refl _)
    (fun _ ih a g => ih a.succ (fun l => g (.cons (m a) l))) n a g

/-- There is no choice of more unit rows than there are rows. -/
theorem unitRowSum_of_lt (n a k : Nat) (h : Nat.lt n k) (m : Nat → Nat → A)
    (g : List (Nat → A) → A) : r.eqv (unitRowSum r n a k m g) r.zero :=
  Nat.rec (motive := fun n => ∀ (a k : Nat) (g : List (Nat → A) → A), Nat.lt n k →
      r.eqv (unitRowSum r n a k m g) r.zero)
    (fun a k g => Nat.casesOn (motive := fun k => Nat.lt Nat.zero k →
        r.eqv (unitRowSum r Nat.zero a k m g) r.zero) k
      (fun h => False.elim (Nat.lt_irrefl _ h)) (fun _ _ => law.refl _))
    (fun n ih a k g => Nat.casesOn (motive := fun k => Nat.lt n.succ k →
        r.eqv (unitRowSum r n.succ a k m g) r.zero) k
      (fun h => False.elim (Nat.not_succ_le_zero _ h))
      (fun k h => law.trans (law.add_congr (ih a.succ k _ (Nat.le_of_succ_le_succ h))
        (ih a.succ k.succ _ (Nat.le_of_succ_le h))) (law.add_zero _))) n a k g h

/-- With all rows replaced the list consists of the rows of the identity matrix. -/
theorem unitRowSum_all (n a : Nat) (m : Nat → Nat → A) (g : List (Nat → A) → A) :
    r.eqv (unitRowSum r n a n m g) (g (rowsFrom n a (identity r))) :=
  Nat.rec (motive := fun n => ∀ (a : Nat) (g : List (Nat → A) → A),
      r.eqv (unitRowSum r n a n m g) (g (rowsFrom n a (identity r)))) (fun _ _ => law.refl _)
    (fun n ih a g => law.trans (law.add_congr (ih a.succ (fun l => g (.cons (identity r a) l)))
      (unitRowSum_of_lt law n a.succ n.succ (Nat.lt_succ_self n) m _)) (law.add_zero _)) n a g

/-- With all rows but one replaced, one row of the identity matrix is replaced by the row of the
matrix with the same index. -/
theorem unitRowSum_all_but_one (n a : Nat) (m : Nat → Nat → A) (g : List (Nat → A) → A) :
    r.eqv (unitRowSum r n.succ a n m g) (sumFrom r n.succ a
      (fun i => g (rowsFrom n.succ a (replaceRow i (m i) (identity r))))) :=
  have head : ∀ (n a : Nat) (g : List (Nat → A) → A),
      r.eqv (g (.cons (m a) (rowsFrom n a.succ (identity r))))
        (g (rowsFrom n.succ a (replaceRow a (m a) (identity r)))) := fun n a g =>
    rel_of_eq law (congrArg g (rowsFrom_replace_head n a (m a) (identity r)).symm)
  Nat.rec (motive := fun n => ∀ (a : Nat) (g : List (Nat → A) → A),
      r.eqv (unitRowSum r n.succ a n m g) (sumFrom r n.succ a
        (fun i => g (rowsFrom n.succ a (replaceRow i (m i) (identity r))))))
    (fun a g => law.trans (head Nat.zero a g) (law.symm (law.add_zero _)))
    (fun n ih a g => law.trans (law.add_comm _ _) (law.add_congr
      (law.trans (unitRowSum_all law n.succ a.succ m (fun l => g (.cons (m a) l)))
        (head n.succ a g))
      (law.trans (ih a.succ (fun l => g (.cons (identity r a) l)))
        (sumFrom_congr law n.succ a.succ _ _ (fun i hi _ => rel_of_eq law (congrArg g
          (rowsFrom_replace_tail n.succ a i hi (m i) (identity r)).symm)))))) n a g

/-! ### Factors of the rows -/

/-- A common factor of all rows of the matrix appears once for each row that is not replaced. -/
theorem unitRowSum_mul (l k a : Nat) (s : A) (m : Nat → Nat → A) {g : List (Nat → A) → A}
    (h : Form r g) :
    r.eqv (unitRowSum r (l.add k) a k (fun i j => r.mul s (m i j)) g)
      (r.mul (r.toCommSemiringOps.pow s l) (unitRowSum r (l.add k) a k m g)) :=
  let m' := fun i j => r.mul s (m i j)
  let P := r.toCommSemiringOps.pow s
  have single : ∀ (a : Nat) (g : List (Nat → A) → A), Form r g → ∀ q,
      r.eqv (g (.cons (m' a) q)) (r.mul s (g (.cons (m a) q))) := fun a g h q =>
    law.trans (h.congr .nil _ (combination r s (m a) r.zero (m a)) q (fun j =>
        Polynomial.prove r law (.cons s (.cons (m a j) (.nil r))) ((x 0).mul (x 1))
          (((x 0).mul (x 1)).add (Expr.zero.mul (x 1))) rfl))
      (law.trans (h.linear .nil s (m a) r.zero (m a) q)
        (Polynomial.prove r law (.cons s (.cons (g (.cons (m a) q)) (.nil r)))
          (((x 0).mul (x 1)).add (Expr.zero.mul (x 1))) ((x 0).mul (x 1)) rfl))
  have factor : ∀ (n a k : Nat) (g g' : List (Nat → A) → A),
      (∀ q, r.eqv (g q) (r.mul s (g' q))) →
        r.eqv (unitRowSum r n a k m g) (r.mul s (unitRowSum r n a k m g')) := fun n =>
    Nat.rec (motive := fun n => ∀ (a k : Nat) (g g' : List (Nat → A) → A),
        (∀ q, r.eqv (g q) (r.mul s (g' q))) →
          r.eqv (unitRowSum r n a k m g) (r.mul s (unitRowSum r n a k m g')))
      (fun _ k _ _ same => Nat.casesOn (motive := fun k => r.eqv (unitRowSum r Nat.zero _ k m _)
          (r.mul s (unitRowSum r Nat.zero _ k m _))) k (same .nil)
        (fun _ => law.symm (law.mul_zero s)))
      (fun _ ih a k _ _ same => Nat.casesOn (motive := fun k =>
          r.eqv (unitRowSum r _ a k m _) (r.mul s (unitRowSum r _ a k m _))) k
        (ih a.succ Nat.zero _ _ (fun q => same (.cons (m a) q)))
        (fun k => law.trans (law.add_congr
            (ih a.succ k _ _ (fun q => same (.cons (identity r a) q)))
            (ih a.succ k.succ _ _ (fun q => same (.cons (m a) q))))
          (law.symm (law.mul_add s _ _)))) n
  have swap : ∀ b c : A, r.eqv (r.mul b (r.mul s c)) (r.mul (r.mul s b) c) := fun b c =>
    Polynomial.prove r law (.cons s (.cons b (.cons c (.nil r))))
      ((x 1).mul ((x 0).mul (x 2))) (((x 0).mul (x 1)).mul (x 2)) rfl
  have main : ∀ (n a k l : Nat) (g : List (Nat → A) → A), Form r g → Eq (l.add k) n →
      r.eqv (unitRowSum r n a k m' g) (r.mul (P l) (unitRowSum r n a k m g)) := fun n =>
    Nat.rec (motive := fun n => ∀ (a k l : Nat) (g : List (Nat → A) → A), Form r g →
        Eq (l.add k) n → r.eqv (unitRowSum r n a k m' g) (r.mul (P l) (unitRowSum r n a k m g)))
      (fun a k => Nat.casesOn (motive := fun k => ∀ (l : Nat) (g : List (Nat → A) → A),
          Form r g → Eq (l.add k) Nat.zero → r.eqv (unitRowSum r Nat.zero a k m' g)
            (r.mul (P l) (unitRowSum r Nat.zero a k m g))) k
        (fun _ g _ e => Eq.subst (motive := fun l => r.eqv (g .nil) (r.mul (P l) (g .nil)))
          e.symm (law.symm (law.one_mul _)))
        (fun _ _ _ _ e => False.elim (Nat.succ_ne_zero _ e)))
      (fun n ih a k => Nat.casesOn (motive := fun k => ∀ (l : Nat) (g : List (Nat → A) → A),
          Form r g → Eq (l.add k) n.succ → r.eqv (unitRowSum r n.succ a k m' g)
            (r.mul (P l) (unitRowSum r n.succ a k m g))) k
        (fun _ g h e => Eq.subst (motive := fun l => r.eqv (unitRowSum r n.succ a Nat.zero m' g)
            (r.mul (P l) (unitRowSum r n.succ a Nat.zero m g))) e.symm
          (law.trans (ih a.succ Nat.zero n _ (h.cons r (m' a)) rfl)
            (law.trans (law.mul_congr (law.refl _) (factor n a.succ Nat.zero _ _ (single a g h)))
              (swap _ _))))
        (fun k l g h e =>
          have below : Eq (l.add k) n := Nat.succ.inj e
          law.trans (law.add_congr (ih a.succ k l _ (h.cons r (identity r a)) below)
              (Nat.casesOn (motive := fun l => Eq (l.add k) n →
                  r.eqv (unitRowSum r n a.succ k.succ m' (fun q => g (.cons (m' a) q)))
                    (r.mul (P l) (unitRowSum r n a.succ k.succ m (fun q => g (.cons (m a) q))))) l
                (fun e =>
                  have more : Nat.lt n k.succ := Eq.subst (motive := fun t => Nat.lt t k.succ)
                    ((Nat.zero_add k).symm.trans e) (Nat.lt_succ_self k)
                  law.trans (unitRowSum_of_lt law n a.succ k.succ more m' _)
                    (law.symm (law.trans (law.mul_congr (law.refl _)
                      (unitRowSum_of_lt law n a.succ k.succ more m _)) (law.mul_zero _))))
                (fun l e => law.trans (ih a.succ k.succ l _ (h.cons r (m' a))
                    ((Nat.succ_add l k).symm.trans e))
                  (law.trans (law.mul_congr (law.refl _)
                    (factor n a.succ k.succ _ _ (single a g h))) (swap _ _))) below))
            (law.symm (law.mul_add _ _ _)))) n
  main (l.add k) a k l g h rfl

/-! ### The coefficients -/

/-- The product of `X` and a polynomial has the constant coefficient zero. -/
theorem coeff_X_mul_zero (p : List A) :
    r.eqv (coeff r.toCommSemiringOps ((polyRing r).mul (X r.toCommSemiringOps) p) Nat.zero)
      r.zero :=
  let lawR := law.toCommSemiringLaws
  law.trans (coeff_add lawR _ _ Nat.zero)
    (law.trans (law.add_zero _) (law.trans (coeff_smul lawR r.zero p Nat.zero) (law.zero_mul _)))

/-- The product of `X` and a polynomial has the coefficients of the polynomial, moved up by one
degree. -/
theorem coeff_X_mul_succ (p : List A) (k : Nat) :
    r.eqv (coeff r.toCommSemiringOps ((polyRing r).mul (X r.toCommSemiringOps) p) k.succ)
      (coeff r.toCommSemiringOps p k) :=
  let lawR := law.toCommSemiringLaws
  have last : r.eqv (coeff r.toCommSemiringOps (List.cons r.zero List.nil) k) r.zero :=
    Nat.casesOn (motive := fun k =>
      r.eqv (coeff r.toCommSemiringOps (List.cons r.zero List.nil) k) r.zero) k (law.refl _)
      (fun _ => law.refl _)
  law.trans (coeff_add lawR _ _ k.succ)
    (law.trans (law.add_congr
        (law.trans (coeff_smul lawR r.zero p k.succ) (law.zero_mul _))
        (law.trans (coeff_add lawR _ _ k) (law.add_congr
          (law.trans (coeff_smul lawR r.one p k) (law.one_mul _)) last)))
      (law.trans (law.zero_add _) (law.add_zero _)))

/-- Let a form `G` of rows of polynomials take the constant value `g` at constant rows. The
coefficient of degree `k` of its value at the rows of `X 1 + m` is the sum of the values of `g` at
the lists in which `k` rows of `m` are replaced by rows of the identity matrix. -/
theorem coeff_form_X_add (m : Nat → Nat → A) (n a k : Nat) {G : List (Nat → List A) → List A}
    {g : List (Nat → A) → A} (h : Form (polyRing r) G)
    (const : ∀ l, (polyRing r).eqv (G (each (fun v j => C (v j)) l)) (C (g l))) :
    r.eqv (coeff r.toCommSemiringOps (G (rowsFrom n a (fun i j =>
        (polyRing r).add (pick (X r.toCommSemiringOps) (polyRing r).zero i j) (C (m i j))))) k)
      (unitRowSum r n a k m g) :=
  let P := polyRing r
  let lawP : P.Laws := polyRingLaws law
  let Y := X r.toCommSemiringOps
  let rows := fun (i j : Nat) => P.add (pick Y P.zero i j) (C (m i j))
  let constRow := fun (v : Nat → A) (j : Nat) => C (v j)
  Nat.rec (motive := fun n => ∀ (a k : Nat) (G : List (Nat → List A) → List A)
      (g : List (Nat → A) → A), Form P G → (∀ l, P.eqv (G (each constRow l)) (C (g l))) →
        r.eqv (coeff r.toCommSemiringOps (G (rowsFrom n a rows)) k) (unitRowSum r n a k m g))
    (fun _ k _ _ _ const => law.trans (const .nil k) (Nat.casesOn (motive := fun k =>
        r.eqv (coeff r.toCommSemiringOps (C _) k) (unitRowSum r Nat.zero _ k m _)) k (law.refl _)
      (fun _ => law.refl _)))
    (fun n ih a k G g h const =>
      let rest := rowsFrom n a.succ rows
      let U := G (.cons (constRow (identity r a)) rest)
      let V := G (.cons (constRow (m a)) rest)
      have split : P.eqv (G (.cons (rows a) rest)) (P.add (P.mul Y U) V) :=
        lawP.trans (h.congr .nil (rows a)
            (combination P Y (constRow (identity r a)) P.one (constRow (m a))) rest
            (fun j => lawP.add_congr
              (lawP.trans (pick_eq_mul lawP Y a j) (lawP.mul_congr (lawP.refl _)
                (rel_of_eq lawP (pick_map C r.one r.zero a j)))) (lawP.symm (lawP.one_mul _))))
          (lawP.trans (h.linear .nil Y (constRow (identity r a)) P.one (constRow (m a)) rest)
            (lawP.add_congr (lawP.refl _) (lawP.one_mul _)))
      have first := fun k => ih a.succ k (fun l => G (.cons (constRow (identity r a)) l))
        (fun l => g (.cons (identity r a) l)) (h.cons P _)
        (fun l => const (.cons (identity r a) l))
      have second := fun k => ih a.succ k (fun l => G (.cons (constRow (m a)) l))
        (fun l => g (.cons (m a) l)) (h.cons P _) (fun l => const (.cons (m a) l))
      law.trans (split k) (law.trans (coeff_add law.toCommSemiringLaws (P.mul Y U) V k)
        (Nat.casesOn (motive := fun k => r.eqv
            (r.add (coeff r.toCommSemiringOps (P.mul Y U) k) (coeff r.toCommSemiringOps V k))
            (unitRowSum r n.succ a k m g)) k
          (law.trans (law.add_congr (coeff_X_mul_zero law U) (second Nat.zero)) (law.zero_add _))
          (fun k => law.add_congr (law.trans (coeff_X_mul_succ law U k) (first k))
            (second k.succ)))))
    n a k G g h const

end Omega.Determinant
