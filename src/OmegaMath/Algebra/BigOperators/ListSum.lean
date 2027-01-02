/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.BigOperators.RangeBilinear
public import OmegaMath.Algebra.Semiring.Polynomial.LinearFactors
public import OmegaInit.Data.List.Basic
import OmegaInit.Data.List.Lemmas

/-!
Omega original.

Sums of the values of a function over the members of a list, in a commutative ring. They are
additive, they can be exchanged with sums over a range, and a homomorphism can be applied to each
term. If all terms except the one of a given member vanish, then the sum is this term.
-/

noncomputable section

@[expose] public section

namespace Omega.CoeffList

open Polynomial (prove e0 e1 e2 e3)

variable {B : Type} {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The sum of the values of `g` at the members of a list. -/
def sumOver (L : List B) (g : B → A) : A :=
  List.rec (motive := fun _ => A) r.zero (fun b _ rest => r.add (g b) rest) L

/-- The sum of the values is the sum of the members of the list of the values. -/
theorem sumOver_eq_memberSum (L : List B) (g : B → A) :
    Eq (sumOver r L g) (memberSum r (List.map g L)) :=
  List.rec (motive := fun L => Eq (sumOver r L g) (memberSum r (List.map g L))) rfl
    (fun b _ ih => congrArg (r.add (g b)) ih) L

/-- The sum over a list of values `φ c` is a sum over the list of the `c`. -/
theorem sumOver_map {D : Type} (φ : D → B) (L : List D) (g : B → A) :
    Eq (sumOver r (List.map φ L) g) (sumOver r L (fun c => g (φ c))) :=
  List.rec (motive := fun L => Eq (sumOver r (List.map φ L) g) (sumOver r L (fun c => g (φ c))))
    rfl (fun c _ ih => congrArg (r.add (g (φ c))) ih) L

variable {r} (law : r.Laws)
include law

/-- Sums with equal terms are equal. -/
theorem sumOver_congr {g h : B → A} {L : List B} (e : ∀ b, List.Mem b L → r.eqv (g b) (h b)) :
    r.eqv (sumOver r L g) (sumOver r L h) :=
  List.rec (motive := fun L => (∀ b, List.Mem b L → r.eqv (g b) (h b)) →
      r.eqv (sumOver r L g) (sumOver r L h)) (fun _ => law.refl _)
    (fun b L ih e => law.add_congr (e b (List.Mem.head L))
      (ih (fun c m => e c (List.Mem.tail b m)))) L e

/-- A sum whose terms are zero is zero. -/
theorem sumOver_eq_zero {g : B → A} {L : List B} (e : ∀ b, List.Mem b L → r.eqv (g b) r.zero) :
    r.eqv (sumOver r L g) r.zero :=
  List.rec (motive := fun L => (∀ b, List.Mem b L → r.eqv (g b) r.zero) →
      r.eqv (sumOver r L g) r.zero) (fun _ => law.refl _)
    (fun b L ih e => law.toCommSemiringLaws.add_eq_zero (e b (List.Mem.head L))
      (ih (fun c m => e c (List.Mem.tail b m)))) L e

/-- The sum over two lists, one after the other, is the sum of the sums. -/
theorem sumOver_append (K L : List B) (g : B → A) :
    r.eqv (sumOver r (List.append K L) g) (r.add (sumOver r K g) (sumOver r L g)) :=
  List.rec (motive := fun K => r.eqv (sumOver r (List.append K L) g)
      (r.add (sumOver r K g) (sumOver r L g))) (law.symm (law.zero_add _))
    (fun b _ ih => law.trans (law.add_congr (law.refl (g b)) ih)
      (law.symm (law.add_assoc _ _ _))) K

/-- The sum of sums of two terms is the sum of the two sums. -/
theorem sumOver_add (L : List B) (g h : B → A) :
    r.eqv (sumOver r L (fun b => r.add (g b) (h b))) (r.add (sumOver r L g) (sumOver r L h)) :=
  List.rec (motive := fun L => r.eqv (sumOver r L (fun b => r.add (g b) (h b)))
      (r.add (sumOver r L g) (sumOver r L h))) (law.symm (law.add_zero _))
    (fun b L ih => law.trans (law.add_congr (law.refl (r.add (g b) (h b))) ih)
      (prove r law (.cons (g b) (.cons (h b) (.cons (sumOver r L g)
          (.cons (sumOver r L h) (.nil r)))))
        ((e0.add e1).add (e2.add e3)) ((e0.add e2).add (e1.add e3)) rfl)) L

/-- A common factor can be moved in front of the sum. -/
theorem sumOver_mul_left (L : List B) (a : A) (g : B → A) :
    r.eqv (sumOver r L (fun b => r.mul a (g b))) (r.mul a (sumOver r L g)) :=
  List.rec (motive := fun L => r.eqv (sumOver r L (fun b => r.mul a (g b)))
      (r.mul a (sumOver r L g))) (law.symm (law.mul_zero a))
    (fun b _ ih => law.trans (law.add_congr (law.refl (r.mul a (g b))) ih)
      (law.symm (law.mul_add _ _ _))) L

/-- A common factor can be moved behind the sum. -/
theorem sumOver_mul_right (L : List B) (g : B → A) (a : A) :
    r.eqv (sumOver r L (fun b => r.mul (g b) a)) (r.mul (sumOver r L g) a) :=
  law.trans (sumOver_congr law (fun b _ => law.mul_comm (g b) a))
    (law.trans (sumOver_mul_left law L a g) (law.mul_comm _ _))

/-- A sum over a list and a sum over a range can be exchanged. -/
theorem sumOver_sum (L : List B) (g : B → Nat → A) (n : Nat) :
    r.eqv (sumOver r L (fun b => r.toCommSemiringOps.sum (g b) n))
      (r.toCommSemiringOps.sum (fun i => sumOver r L (fun b => g b i)) n) :=
  Nat.rec (motive := fun n => r.eqv (sumOver r L (fun b => r.toCommSemiringOps.sum (g b) n))
      (r.toCommSemiringOps.sum (fun i => sumOver r L (fun b => g b i)) n))
    (sumOver_eq_zero law (fun _ _ => law.refl r.zero))
    (fun n ih => law.trans (sumOver_add law L (fun b => r.toCommSemiringOps.sum (g b) n)
      (fun b => g b n)) (law.add_congr ih (law.refl _))) n

/-- The sum of the one over a list is the length of the list. -/
theorem sumOver_one (L : List B) : r.eqv (sumOver r L (fun _ => r.one))
    (r.toCommSemiringOps.nsmul L.length r.one) :=
  List.rec (motive := fun L => r.eqv (sumOver r L (fun _ => r.one))
      (r.toCommSemiringOps.nsmul L.length r.one)) (law.refl _)
    (fun _ L ih => law.trans (law.add_congr (law.refl r.one) ih)
      (law.add_comm r.one (r.toCommSemiringOps.nsmul L.length r.one))) L

/-- The sum over a list in which each member is repeated. -/
theorem sumOver_withMultiplicity (L : List (Prod B Nat)) (g : B → A) :
    r.eqv (sumOver r (withMultiplicity L) g)
      (sumOver r L (fun a => r.toCommSemiringOps.nsmul a.snd (g a.fst))) :=
  have step : ∀ (c : B) (m : Nat) (K : List B), r.eqv (sumOver r (repeated c m K) g)
      (r.add (r.toCommSemiringOps.nsmul m (g c)) (sumOver r K g)) := fun c m K =>
    Nat.rec (motive := fun m => r.eqv (sumOver r (repeated c m K) g)
        (r.add (r.toCommSemiringOps.nsmul m (g c)) (sumOver r K g))) (law.symm (law.zero_add _))
      (fun m ih => law.trans (law.add_congr (law.refl (g c)) ih)
        (prove r law (.cons (g c) (.cons (r.toCommSemiringOps.nsmul m (g c))
            (.cons (sumOver r K g) (.nil r))))
          (e0.add (e1.add e2)) ((e1.add e0).add e2) rfl)) m
  List.rec (motive := fun L => r.eqv (sumOver r (withMultiplicity L) g)
      (sumOver r L (fun a => r.toCommSemiringOps.nsmul a.snd (g a.fst)))) (law.refl _)
    (fun a L ih => law.trans (step a.fst a.snd (withMultiplicity L))
      (law.add_congr (law.refl _) ih)) L

/-- If for two different places of a list the terms `g b d` and `g d b` vanish, then the sum of the
terms `g b d` over the members `b` is the term `g d d`. -/
theorem sumOver_single {g : B → B → A} {L : List B}
    (apart : List.Pairwise (fun b d => And (r.eqv (g b d) r.zero) (r.eqv (g d b) r.zero)) L)
    {d : B} (m : List.Mem d L) : r.eqv (sumOver r L (fun b => g b d)) (g d d) :=
  List.Pairwise.rec (R := fun b d => And (r.eqv (g b d) r.zero) (r.eqv (g d b) r.zero))
    (motive := fun L _ => List.Mem d L → r.eqv (sumOver r L (fun b => g b d)) (g d d))
    (fun m => False.elim (List.not_mem_nil m))
    (fun {_ L} first _ ih m => (List.mem_cons.mp m).elim
      (fun e => Eq.subst (motive := fun b => (∀ c, List.Mem c L →
          And (r.eqv (g b c) r.zero) (r.eqv (g c b) r.zero)) →
            r.eqv (r.add (g b d) (sumOver r L (fun b => g b d))) (g d d)) e
        (fun first => law.trans (law.add_congr (law.refl _)
          (sumOver_eq_zero law (fun c h => (first c h).right))) (law.add_zero _)) first)
      (fun m => law.trans (law.add_congr (first d m).left (ih m)) (law.zero_add _))) apart m

omit law in
/-- A homomorphism can be applied to each term of a sum. -/
theorem map_sumOver {D : Type} {relation' : D → D → Prop} {s : CommRingOps D relation'}
    (lawS : s.Laws) {f : A → D} (hf : r.toCommSemiringOps.IsHom s.toCommSemiringOps f)
    (L : List B) (g : B → A) :
    s.eqv (f (sumOver r L g)) (sumOver s L (fun b => f (g b))) :=
  List.rec (motive := fun L => s.eqv (f (sumOver r L g)) (sumOver s L (fun b => f (g b))))
    hf.map_zero (fun b L ih => lawS.trans (hf.map_add (g b) (sumOver r L g))
      (lawS.add_congr (lawS.refl _) ih)) L

end Omega.CoeffList
