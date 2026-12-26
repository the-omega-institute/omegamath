/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.QuadraticExt.Polynomial

/-!
Omega original.

Square arrays of ring elements that come from differences of one family. The identity between
three indices is necessary and sufficient, and the family is unique up to a common shift.
-/

noncomputable section

@[expose] public section

namespace Omega.DifferenceArray

open Polynomial (Expr Variables)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation) {I : Type u}

/-- An array consists of the differences of a family exactly when it adds along three indices. -/
theorem exists_differences_iff (law : r.Laws) (base : I) (v : I → I → A) :
    Iff (∀ j k l, r.eqv (r.add (v j k) (v k l)) (v j l))
      (Exists (fun s : I → A => ∀ j k, r.eqv (v j k) (r.sub (s j) (s k)))) :=
  let x : Expr := .var 0
  let y : Expr := .var 1
  let z : Expr := .var 2
  Iff.intro
    (fun h => ⟨fun j => v j base, fun j k =>
      law.trans (Polynomial.prove r law (.cons (v j k) (.cons (v k base) (.nil r))) x
        ((x.add y).sub y) rfl)
        (law.sub_congr (h j k base) (law.refl (v k base)))⟩)
    (fun ⟨s, h⟩ j k l => law.trans (law.add_congr (h j k) (h k l))
      (law.trans (Polynomial.prove r law (.cons (s j) (.cons (s k) (.cons (s l) (.nil r))))
        ((x.sub y).add (y.sub z))
        (x.sub z) rfl) (law.symm (h j l))))

/-- Two families with the same differences differ by a constant. -/
theorem differences_unique (law : r.Laws) (base : I) (s t : I → A)
    (h : ∀ j k, r.eqv (r.sub (s j) (s k)) (r.sub (t j) (t k))) :
    Exists (fun c : A => ∀ j, r.eqv (s j) (r.add (t j) c)) :=
  let x : Expr := .var 0
  let y : Expr := .var 1
  let z : Expr := .var 2
  ⟨r.sub (s base) (t base), fun j =>
    law.trans (Polynomial.prove r law (.cons (s j) (.cons (s base) (.cons (t base) (.nil r)))) x
      ((x.sub y).add y) rfl)
      (law.trans (law.add_congr (h j base) (law.refl (s base)))
        (Polynomial.prove r law (.cons (t j) (.cons (s base) (.cons (t base) (.nil r))))
          ((x.sub z).add y)
          (x.add (y.sub z)) rfl))⟩

/-- An array satisfies `W j k + W k l - W j l = 1` for all indices exactly when it has the form
`W j k = 1 - c (s j - s k)`, where `c` is any fixed unit of the ring. Over the complex numbers with
`c` the imaginary unit divided by a real number, the entrywise reciprocals of a matrix with
nonzero entries satisfy this when the matrix is a normalized Cauchy matrix. -/
theorem exists_unit_differences_iff (law : r.Laws) (base : I) (c d : A)
    (unit : r.eqv (r.mul c d) r.one) (w : I → I → A) :
    Iff (∀ j k l, r.eqv (r.sub (r.add (w j k) (w k l)) (w j l)) r.one)
      (Exists (fun s : I → A => ∀ j k,
        r.eqv (w j k) (r.sub r.one (r.mul c (r.sub (s j) (s k)))))) :=
  let x : Expr := .var 0
  let y : Expr := .var 1
  let z : Expr := .var 2
  let e : Expr := .one
  Iff.intro
    (fun h => ⟨fun j => r.mul d (r.sub r.one (w j base)), fun j k =>
      have scaled : r.eqv (r.mul c (r.sub (r.mul d (r.sub r.one (w j base)))
          (r.mul d (r.sub r.one (w k base))))) (r.sub (w k base) (w j base)) :=
        law.trans (Polynomial.prove r law (.cons c (.cons d (.cons (w j base) (.cons (w k base)
          (.nil r)))))
            (x.mul ((y.mul (e.sub z)).sub (y.mul (e.sub (.var 3)))))
            ((x.mul y).mul ((Expr.var 3).sub z)) rfl)
          (law.trans (law.mul_congr unit (law.refl _)) (law.one_mul _))
      law.trans (Polynomial.prove r law (.cons (w j k) (.cons (w k base) (.cons (w j base)
        (.nil r)))) x
          ((((x.add y).sub z).sub (y.sub z))) rfl)
        (law.sub_congr (h j k base) (law.symm scaled))⟩)
    (fun ⟨s, h⟩ j k l => law.trans
      (law.sub_congr (law.add_congr (h j k) (h k l)) (h j l))
      (Polynomial.prove r law (.cons c (.cons (s j) (.cons (s k) (.cons (s l) (.nil r)))))
        (((e.sub (x.mul (y.sub z))).add (e.sub (x.mul (z.sub (.var 3))))).sub
          (e.sub (x.mul (y.sub (.var 3))))) e rfl))

/-- The differences `1`, `1` and `3` on the three pairs of three indices come from no family of
integers, although each of them alone does. -/
theorem no_family_with_differences_one_one_three (s : Nat → Int) :
    Not (And (Eq ((s 1).sub (s 0)) Int.one) (And (Eq ((s 2).sub (s 1)) Int.one)
      (Eq ((s 2).sub (s 0)) (.ofNat 3)))) :=
  fun ⟨first, second, third⟩ =>
    have sum : Eq (((s 2).sub (s 1)).add ((s 1).sub (s 0))) ((s 2).sub (s 0)) :=
      Polynomial.prove intRing intRingLaws (.cons (s 0) (.cons (s 1) (.cons (s 2) (.nil intRing))))
        (((Expr.var 2).sub (.var 1)).add ((Expr.var 1).sub (.var 0))) ((Expr.var 2).sub (.var 0))
        rfl
    have two : Eq (Int.ofNat 2) (.ofNat 3) :=
      (Eq.map₂ Int.add second first).symm.trans (sum.trans third)
    Nat.succ_ne_zero 0 (Nat.succ.inj (Nat.succ.inj (Int.ofNat_inj.mp two))).symm

end Omega.DifferenceArray
