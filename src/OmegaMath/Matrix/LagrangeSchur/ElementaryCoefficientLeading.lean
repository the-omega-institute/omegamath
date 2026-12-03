/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.ElementaryCoefficientEvaluation

/-!
Omega original.

The coefficient at the existing natural root count is one.
Only the established coefficient recurrence and its first overflow zero are used.
No root distinctness, degree, polynomial, or new carrier is assumed.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.ElementaryCoefficientLeading

open ElementaryCoefficientTerms

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

private theorem one_add (n : Nat) : Eq (Nat.zero.succ.add n) n.succ :=
  (Nat.succ_add Nat.zero n).trans (congrArg Nat.succ (Nat.zero_add n))

variable (law : r.Laws)
include law

/-- The ascending coefficient at the number of stored root positions is one. -/
theorem coefficient_top_one (roots : Sequence A) :
    r.eqv
      (coefficient r roots
        (Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) roots))
      r.one :=
  Sequence.rec (motive := fun roots =>
    r.eqv (coefficient r roots
      (Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) roots)) r.one)
    (law.add_zero r.one)
    (fun zAt roots ih =>
      let n := Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) roots
      have atSuccessor : r.eqv (coefficient r (.consFn zAt roots) n.succ) r.one :=
        law.trans (coefficient_cons_succ r law zAt roots n)
          (law.trans
            (law.add_congr ih
              (law.trans
                (law.mul_congr (law.refl (r.neg (zAt .false)))
                  (ElementaryCoefficientEvaluation.coefficient_next_zero r law roots))
                (law.mul_zero (r.neg (zAt .false)))))
            (law.add_zero r.one))
      Eq.subst (motive := fun index =>
        r.eqv (coefficient r (.consFn zAt roots) index) r.one)
        (one_add n).symm atSuccessor) roots

end Omega.LagrangeSchur.ElementaryCoefficientLeading
