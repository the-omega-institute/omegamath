/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Basic
public import OmegaMath.Algebra.Semiring.Polynomial.Ring

/-!
Omega original.

Homomorphisms between commutative rings commute with determinants. So the determinant of a matrix of
polynomials, evaluated at a point, is the determinant of the matrix of the values.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

variable {A B : Type} {relation : A → A → Prop} {relation' : B → B → Prop}

/-- The row with the map `f` applied to every entry. -/
def mapRow (f : A → B) (v : Nat → A) (j : Nat) : B := f (v j)

variable {r : CommRingOps A relation} {s : CommRingOps B relation'} {f : A → B}
variable (hf : r.toCommSemiringOps.IsHom s.toCommSemiringOps f) (law : r.Laws) (lawS : s.Laws)
include hf law lawS

/-- A homomorphism maps an expansion along a column to the expansion of the mapped rows. -/
theorem map_expand (c : Nat) (l : List (Nat → A)) (g : List (Nat → A) → A)
    (h : List (Nat → B) → B) (same : ∀ k, s.eqv (f (g k)) (h (each (mapRow f) k))) :
    s.eqv (f (expand r c g l)) (expand s c h (each (mapRow f) l)) :=
  List.rec (motive := fun l => ∀ (g : List (Nat → A) → A) (h : List (Nat → B) → B),
      (∀ k, s.eqv (f (g k)) (h (each (mapRow f) k))) →
        s.eqv (f (expand r c g l)) (expand s c h (each (mapRow f) l)))
    (fun _ _ _ => hf.map_zero)
    (fun v l ih g h same => lawS.trans (hf.map_sub law lawS _ _)
      (lawS.sub_congr
        (lawS.trans (hf.map_mul (v c) (g l)) (lawS.mul_congr (lawS.refl _) (same l)))
        (ih (fun k => g (.cons v k)) (fun k => h (.cons (mapRow f v) k))
          (fun k => same (.cons v k))))) l g h same

/-- A homomorphism maps the determinant of listed rows to the determinant of the mapped rows. -/
theorem map_minor (n c : Nat) (l : List (Nat → A)) :
    s.eqv (f (minor r n c l)) (minor s n c (each (mapRow f) l)) :=
  Nat.rec (motive := fun n => ∀ (c : Nat) (l : List (Nat → A)),
      s.eqv (f (minor r n c l)) (minor s n c (each (mapRow f) l)))
    (fun c l => List.casesOn (motive := fun l =>
        s.eqv (f (minor r Nat.zero c l)) (minor s Nat.zero c (each (mapRow f) l))) l
      hf.map_one (fun _ _ => hf.map_zero))
    (fun n ih c l => map_expand hf law lawS c l (minor r n c.succ) (minor s n c.succ)
      (ih c.succ)) n c l

/-- A homomorphism maps the determinant of a matrix to the determinant of the matrix of the mapped
entries. -/
theorem map_det (n : Nat) (m : Nat → Nat → A) :
    s.eqv (f (det r n m)) (det s n (fun i j => f (m i j))) :=
  Eq.subst (motive := fun l => s.eqv (f (det r n m)) (minor s n Nat.zero l))
    (each_rowsFrom (mapRow f) n Nat.zero m)
    (map_minor hf law lawS n Nat.zero (rowsFrom n Nat.zero m))

omit hf lawS
open CoeffList (eval polyRing polyRingLaws eval_isRingHom) in
/-- The value at `x` of the determinant of a matrix of polynomials is the determinant of the matrix
of the values at `x`. -/
theorem eval_det (n : Nat) (m : Nat → Nat → List A) (x : A) :
    r.eqv (eval r.toCommSemiringOps (det (polyRing r) n m) x)
      (det r n (fun i j => eval r.toCommSemiringOps (m i j) x)) :=
  map_det (r := polyRing r) (eval_isRingHom law x) (polyRingLaws law) law n m

end Omega.Determinant
