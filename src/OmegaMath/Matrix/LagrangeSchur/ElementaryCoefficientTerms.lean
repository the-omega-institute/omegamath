/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.SequenceAppend
public import OmegaMath.Matrix.LagrangeSchur.ComplexGram
public import OmegaMath.Algebra.QuadraticExt.Operations
public import OmegaMath.Data.Nat.Choose.Basic

/-!
Omega original.

Ascending coefficient term sequences for products of linear root factors.
Counts are existing natural Sequence sums; terms retain positional multiplicities.
No subset, length, polynomial, or degree carrier is introduced.
Exact counts and unit-norm preservation supply the coefficient bound and
finite polynomial evaluation consumers.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.ElementaryCoefficientTerms

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- Terms whose sum is the coefficient of X^j in the product of (X-z).
The head root contributes -z to the constant part and one to the shifted part. -/
def terms (roots : Sequence A) (j : Nat) : Sequence A :=
  (Sequence.rec (motive := fun _ => Nat → Sequence A)
    (Nat.rec (Sequence.cons r.one .nil) (fun _ _ => .nil))
    (fun zAt _ previous =>
      Nat.rec
        (Sequence.map (fun x => r.mul (r.neg (zAt .false)) x) (previous Nat.zero))
        (fun j _ => Sequence.append (previous j)
          (Sequence.map (fun x => r.mul (r.neg (zAt .false)) x) (previous j.succ)))) roots) j

def coefficient (roots : Sequence A) (j : Nat) : A :=
  (terms r roots j).sum r.zero r.add (fun x => x)

private theorem count_map {α β : Type} (f : α → β) (xs : Sequence α) :
    Eq (Sequence.sum Nat.zero Nat.add (fun _ : β => Nat.zero.succ) (Sequence.map f xs))
      (Sequence.sum Nat.zero Nat.add (fun _ : α => Nat.zero.succ) xs) :=
  Sequence.sum_map_eq Nat.zero Nat.add f (fun _ : β => Nat.zero.succ) xs

private theorem one_add (n : Nat) : Eq (Nat.zero.succ.add n) n.succ :=
  (Nat.succ_add Nat.zero n).trans (congrArg Nat.succ (Nat.zero_add n))

/-- The number of terms is exactly choose(number of root positions,j), including overflow. -/
theorem terms_count (roots : Sequence A) (j : Nat) :
    Eq (Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) (terms r roots j))
      (Nat.choose (Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) roots) j) :=
  Sequence.rec (motive := fun roots => ∀ j : Nat,
    Eq (Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) (terms r roots j))
      (Nat.choose (Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) roots) j))
    (fun j => Nat.rec (motive := fun j =>
      Eq (Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) (terms r .nil j))
        (Nat.choose Nat.zero j))
      ((Nat.add_zero Nat.zero.succ).trans (Nat.choose_zero_right Nat.zero).symm)
      (fun j _ => (Nat.choose_zero_succ j).symm) j)
    (fun zAt tail ih j =>
      let n := Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) tail
      let multiply := fun x => r.mul (r.neg (zAt .false)) x
      Nat.rec (motive := fun j =>
        Eq (Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ)
          (terms r (.consFn zAt tail) j)) (Nat.choose (Nat.zero.succ.add n) j))
        ((count_map multiply (terms r tail Nat.zero)).trans
          ((ih Nat.zero).trans ((Nat.choose_zero_right n).trans
            (Nat.choose_zero_right (Nat.zero.succ.add n)).symm)))
        (fun j _ =>
          (Sequence.sum_append_nat (fun _ : A => Nat.zero.succ) (terms r tail j)
            (Sequence.map multiply (terms r tail j.succ))).trans
            ((Eq.map₂ Nat.add (ih j)
              ((count_map multiply (terms r tail j.succ)).trans (ih j.succ))).trans
              ((Nat.choose_succ_succ n j).symm.trans
                (congrArg (fun upper : Nat => Nat.choose upper j.succ) (one_add n)).symm))) j) roots j

/-- Closure is stated directly on the existing term values, with no new unit carrier. -/
theorem all_terms_closed (p : A → Prop) (hone : p r.one)
    (hmul : ∀ z x, p z → p x → p (r.mul (r.neg z) x)) (roots : Sequence A)
    (hroots : Sequence.All p roots) (j : Nat) : Sequence.All p (terms r roots j) :=
  Sequence.rec (motive := fun roots => ∀ j : Nat,
    Sequence.All p roots → Sequence.All p (terms r roots j))
    (fun j => Nat.rec (motive := fun j =>
      Sequence.All p (.nil : Sequence A) → Sequence.All p (terms r .nil j))
      (fun _ => And.intro hone True.intro)
      (fun _ _ _ => True.intro) j)
    (fun zAt tail ih j h =>
      let multiply := fun x => r.mul (r.neg (zAt .false)) x
      let preserve := fun x hx => hmul (zAt .false) x h.left hx
      Nat.rec (motive := fun j => Sequence.All p (terms r (.consFn zAt tail) j))
        (Sequence.all_map p p multiply preserve (terms r tail Nat.zero) (ih Nat.zero h.right))
        (fun j _ => Sequence.all_append p (terms r tail j)
          (Sequence.map multiply (terms r tail j.succ)) (ih j h.right)
          (Sequence.all_map p p multiply preserve (terms r tail j.succ) (ih j.succ h.right))) j)
    roots j hroots

/-- Two rational variables: z.scalar,z.linear. -/
private theorem norm_neg (z : RatQuadPoly Int.zero Int.one.neg) :
    (QuadPoly.norm rationalRing (QuadPoly.neg rationalRing z)).Equivalent (QuadPoly.norm rationalRing z) :=
  let vars := Polynomial.Variables.cons z.scalar (.cons z.linear (Polynomial.Variables.nil rationalRing))
  rationalRingLaws.trans
    (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws (QuadPoly.neg rationalRing z))
    (rationalRingLaws.trans
      (Polynomial.prove rationalRing rationalRingLaws vars
        (Polynomial.Expr.add (Polynomial.Expr.neg Polynomial.e0).square
          (Polynomial.Expr.neg Polynomial.e1).square)
        (Polynomial.Expr.add Polynomial.e0.square Polynomial.e1.square) rfl)
      (rationalRingLaws.symm (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws z)))

/-- Unit roots give unit-norm products at every coefficient, including empty term sequences. -/
theorem terms_norm_one (roots : Sequence (RatQuadPoly Int.zero Int.one.neg))
    (hroots : Sequence.All (fun z => (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one) roots)
    (j : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    Sequence.All (fun z => (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one) (terms gr roots j) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  all_terms_closed gr (fun z => (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one)
    (QuadPoly.norm_one rationalRingLaws)
    (fun z x hz hx => rationalRingLaws.trans
      (QuadPoly.norm_mul rationalRingLaws (QuadPoly.neg rationalRing z) x)
      (rationalRingLaws.trans
        (rationalRingLaws.mul_congr (rationalRingLaws.trans (norm_neg z) hz) hx)
        (rationalRingLaws.mul_one FiniteRatio.one))) roots hroots j

variable (law : r.Laws)
include law

private theorem sum_map_mul_left (a : A) (xs : Sequence A) :
    r.eqv ((Sequence.map (fun x => r.mul a x) xs).sum r.zero r.add (fun x => x))
      (r.mul a (xs.sum r.zero r.add (fun x => x))) :=
  law.trans (Sequence.sum_map r law (fun x => r.mul a x) (fun x => x) xs)
    (law.trans
      (Sequence.sum_congr r law (fun x => r.mul a x) (fun x => r.mul x a) xs
        (Sequence.all_of_forall _ (fun x => law.mul_comm a x) xs))
      (law.trans (Sequence.sum_mul_right r law (fun x => x) a xs)
        (law.mul_comm (xs.sum r.zero r.add (fun x => x)) a)))

/-- The head root multiplies the old constant coefficient by -z. -/
theorem coefficient_cons_zero (zAt : Bool → A) (roots : Sequence A) :
    r.eqv (coefficient r (.consFn zAt roots) Nat.zero)
      (r.mul (r.neg (zAt .false)) (coefficient r roots Nat.zero)) :=
  sum_map_mul_left r law (r.neg (zAt .false)) (terms r roots Nat.zero)

/-- Ascending coefficient recurrence for multiplying by X-z, with no degree API. -/
theorem coefficient_cons_succ (zAt : Bool → A) (roots : Sequence A) (j : Nat) :
    r.eqv (coefficient r (.consFn zAt roots) j.succ)
      (r.add (coefficient r roots j)
        (r.mul (r.neg (zAt .false)) (coefficient r roots j.succ))) :=
  law.trans (Sequence.sum_append r law (fun x => x) (terms r roots j)
    (Sequence.map (fun x => r.mul (r.neg (zAt .false)) x) (terms r roots j.succ)))
    (law.add_congr (law.refl (coefficient r roots j))
      (sum_map_mul_left r law (r.neg (zAt .false)) (terms r roots j.succ)))

end Omega.LagrangeSchur.ElementaryCoefficientTerms
