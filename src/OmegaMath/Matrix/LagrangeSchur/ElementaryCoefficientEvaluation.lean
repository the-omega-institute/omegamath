/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.ElementaryCoefficientTerms
public import OmegaMath.Algebra.NaturalSignedBinomial
public import OmegaMath.Algebra.BigOperators.RangeRing

/-!
Omega original.

Evaluation of the existing ascending coefficient term sequences.
Both sides use existing folds: sumRange for coefficients and Sequence.sum for roots.
Root positions may repeat. No polynomial, degree, subset, or new carrier is introduced.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.ElementaryCoefficientEvaluation

open Polynomial
open ElementaryCoefficientTerms

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

private abbrev evalPrefix (roots : Sequence A) (t : A) (bound : Nat) : A :=
  sumRange r.zero r.add
    (fun j => r.mul (coefficient r roots j) (r.powNat t j)) bound

private abbrev rootProduct (roots : Sequence A) (t : A) : A :=
  Sequence.sum r.one r.mul (fun z => r.sub t z) roots

private theorem one_add (n : Nat) : Eq (Nat.zero.succ.add n) n.succ :=
  (Nat.succ_add Nat.zero n).trans (congrArg Nat.succ (Nat.zero_add n))

private theorem all_imp (p q : A → Prop) (h : ∀ x, p x → q x) (xs : Sequence A) :
    Sequence.All p xs → Sequence.All q xs :=
  Sequence.rec (motive := fun xs => Sequence.All p xs → Sequence.All q xs)
    (fun _ => True.intro)
    (fun x _ ih hx => And.intro (h (x .false) hx.left) (ih hx.right)) xs

variable (law : r.Laws)
include law

private theorem sum_zero_of_count_zero (xs : Sequence A)
    (h : Eq (Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) xs) Nat.zero) :
    r.eqv (Sequence.sum r.zero r.add (fun x => x) xs) r.zero :=
  Sequence.rec (motive := fun xs =>
    Eq (Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) xs) Nat.zero →
      r.eqv (Sequence.sum r.zero r.add (fun x => x) xs) r.zero)
    (fun _ => law.refl r.zero)
    (fun _ tail _ h =>
      let n := Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) tail
      False.elim (Nat.succ_ne_zero n ((one_add n).symm.trans h))) xs h

/-- The coefficient immediately above the root count is zero, including no roots. -/
theorem coefficient_next_zero (roots : Sequence A) :
    r.eqv
      (coefficient r roots
        (Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) roots).succ)
      r.zero :=
  let n := Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) roots
  sum_zero_of_count_zero r law (terms r roots n.succ)
    ((terms_count r roots n.succ).trans (SignedBinomial.choose_next_zero n))

private theorem prefix_one (roots : Sequence A) (t : A) :
    r.eqv (evalPrefix r roots t Nat.zero.succ) (coefficient r roots Nat.zero) :=
  law.trans (law.zero_add (r.mul (coefficient r roots Nat.zero) r.one))
    (law.mul_one (coefficient r roots Nat.zero))

private theorem move_power_factor (x t p : A) :
    r.eqv (r.mul x (r.mul t p)) (r.mul t (r.mul x p)) :=
  let vars := Variables.cons x (.cons t (.cons p (Variables.nil r)))
  prove r law vars (.mul e0 (.mul e1 e2)) (.mul e1 (.mul e0 e2)) rfl

private theorem add_cross (a b c d : A) :
    r.eqv (r.add (r.add a b) (r.add c d)) (r.add (r.add a d) (r.add b c)) :=
  let vars := Variables.cons a (.cons b (.cons c (.cons d (Variables.nil r))))
  prove r law vars (.add (.add e0 e1) (.add e2 e3))
    (.add (.add e0 e3) (.add e1 e2)) rfl

/-- A finite-evalPrefix evaluation recurrence, before imposing any bound on coefficients. -/
private theorem prefix_cons (zAt : Bool → A) (roots : Sequence A) (t : A) (n : Nat) :
    r.eqv (evalPrefix r (.consFn zAt roots) t n.succ)
      (r.add (r.mul (r.neg (zAt .false)) (evalPrefix r roots t n.succ))
        (r.mul t (evalPrefix r roots t n))) :=
  let a := r.neg (zAt .false)
  Nat.rec (motive := fun n =>
    r.eqv (evalPrefix r (.consFn zAt roots) t n.succ)
      (r.add (r.mul a (evalPrefix r roots t n.succ))
        (r.mul t (evalPrefix r roots t n))))
    (have left :
        r.eqv (evalPrefix r (.consFn zAt roots) t Nat.zero.succ)
          (r.mul a (coefficient r roots Nat.zero)) :=
       law.trans (prefix_one r law (.consFn zAt roots) t)
         (coefficient_cons_zero r law zAt roots)
     have right :
        r.eqv
          (r.add (r.mul a (evalPrefix r roots t Nat.zero.succ))
            (r.mul t (evalPrefix r roots t Nat.zero)))
          (r.mul a (coefficient r roots Nat.zero)) :=
       law.trans
         (law.add_congr
           (law.mul_congr (law.refl a) (prefix_one r law roots t))
           (law.mul_zero t))
         (law.add_zero (r.mul a (coefficient r roots Nat.zero)))
     law.trans left (law.symm right))
    (fun n ih =>
      let x := r.mul (coefficient r roots n) (r.powNat t n)
      let y := r.mul (coefficient r roots n.succ) (r.powNat t n.succ)
      have last :
          r.eqv
            (r.mul (coefficient r (.consFn zAt roots) n.succ) (r.powNat t n.succ))
            (r.add (r.mul t x) (r.mul a y)) :=
        law.trans
          (law.mul_congr (coefficient_cons_succ r law zAt roots n)
            (law.refl (r.powNat t n.succ)))
          (law.trans
            (law.add_mul (coefficient r roots n)
              (r.mul a (coefficient r roots n.succ)) (r.powNat t n.succ))
            (law.add_congr
              (move_power_factor r law (coefficient r roots n) t (r.powNat t n))
              (law.mul_assoc a (coefficient r roots n.succ) (r.powNat t n.succ))))
      law.trans (law.add_congr ih last)
        (law.trans
          (add_cross r law
            (r.mul a (evalPrefix r roots t n.succ)) (r.mul t (evalPrefix r roots t n))
            (r.mul t x) (r.mul a y))
          (law.add_congr
            (law.symm (law.mul_add a (evalPrefix r roots t n.succ) y))
            (law.symm (law.mul_add t (evalPrefix r roots t n) x))))) n

private theorem prefix_trim (roots : Sequence A) (t : A) :
    let n := Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) roots
    r.eqv (evalPrefix r roots t n.succ.succ) (evalPrefix r roots t n.succ) :=
  let n := Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) roots
  law.trans
    (law.add_congr (law.refl (evalPrefix r roots t n.succ))
      (law.trans
        (law.mul_congr (coefficient_next_zero r law roots) (law.refl (r.powNat t n.succ)))
        (law.zero_mul (r.powNat t n.succ))))
    (law.add_zero (evalPrefix r roots t n.succ))

private theorem factor_cons (z t e : A) :
    r.eqv (r.add (r.mul (r.neg z) e) (r.mul t e)) (r.mul (r.sub t z) e) :=
  let vars := Variables.cons z (.cons t (.cons e (Variables.nil r)))
  prove r law vars (.add (.mul (.neg e0) e2) (.mul e1 e2))
    (.mul (.sub e1 e0) e2) rfl

/-- Evaluation of the ascending coefficients is the product of the root factors.
The bound is the existing natural Sequence sum, and repeated roots are unrestricted. -/
theorem evaluate_product (roots : Sequence A) (t : A) :
    r.eqv
      (sumRange r.zero r.add
        (fun j => r.mul (coefficient r roots j) (r.powNat t j))
        (Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) roots).succ)
      (Sequence.sum r.one r.mul (fun z => r.sub t z) roots) :=
  Sequence.rec (motive := fun roots =>
    r.eqv (evalPrefix r roots t
      (Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) roots).succ)
      (rootProduct r roots t))
    (law.trans (prefix_one r law .nil t) (law.add_zero r.one))
    (fun zAt roots ih =>
      let n := Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) roots
      have normalized :
          r.eqv (evalPrefix r (.consFn zAt roots) t n.succ.succ)
            (rootProduct r (.consFn zAt roots) t) :=
        law.trans (prefix_cons r law zAt roots t n.succ)
          (law.trans
            (law.add_congr
              (law.mul_congr (law.refl (r.neg (zAt .false))) (prefix_trim r law roots t))
              (law.refl (r.mul t (evalPrefix r roots t n.succ))))
            (law.trans (factor_cons r law (zAt .false) t (evalPrefix r roots t n.succ))
              (law.mul_congr (law.refl (r.sub t (zAt .false))) ih)))
      Eq.subst (motive := fun bound =>
        r.eqv (evalPrefix r (.consFn zAt roots) t bound)
          (rootProduct r (.consFn zAt roots) t))
        (congrArg Nat.succ (one_add n)).symm normalized) roots

private theorem sub_self (a : A) : r.eqv (r.sub a a) r.zero :=
  let vars := Variables.cons a (Variables.nil r)
  prove r law vars (.sub e0 e0) .zero rfl

private theorem product_all_roots (roots : Sequence A) :
    Sequence.All (fun t => r.eqv (rootProduct r roots t) r.zero) roots :=
  Sequence.rec (motive := fun roots =>
    Sequence.All (fun t => r.eqv (rootProduct r roots t) r.zero) roots)
    True.intro
    (fun zAt roots ih =>
      And.intro
        (law.trans
          (law.mul_congr (sub_self r law (zAt .false))
            (law.refl (rootProduct r roots (zAt .false))))
          (law.zero_mul (rootProduct r roots (zAt .false))))
        (all_imp (fun t => r.eqv (rootProduct r roots t) r.zero)
          (fun t => r.eqv (rootProduct r (.consFn zAt roots) t) r.zero)
          (fun t ht => law.trans
            (law.mul_congr (law.refl (r.sub t (zAt .false))) ht)
            (law.mul_zero (r.sub t (zAt .false)))) roots ih)) roots

/-- Every stored root position is a zero of the complete coefficient evaluation.
All is positional, so this also covers repeated roots without any distinctness premise. -/
theorem all_roots_vanish (roots : Sequence A) :
    Sequence.All (fun t => r.eqv
      (sumRange r.zero r.add
        (fun j => r.mul (coefficient r roots j) (r.powNat t j))
        (Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) roots).succ)
      r.zero) roots :=
  all_imp (fun t => r.eqv (rootProduct r roots t) r.zero)
    (fun t => r.eqv (evalPrefix r roots t
      (Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) roots).succ) r.zero)
    (fun t ht => law.trans (evaluate_product r law roots t) ht) roots
    (product_all_roots r law roots)

end Omega.LagrangeSchur.ElementaryCoefficientEvaluation
