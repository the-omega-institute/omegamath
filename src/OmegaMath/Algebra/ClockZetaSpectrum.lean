/-
Copyright (c) 2027 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Algebra.ClosedWord.Coordinates
public import OmegaMath.Combinatorics.TernaryTensorBridge

/-!
Exact cyclotomic and unit-modulus conclusions for eigenvectors of order-three
clocks. The clocks, their one fixed point and 21 three-cycles, and their 42 free
integer difference coordinates are the existing `Omega.ClosedWord` objects.
This module adds scalar-extension theorems and concrete Eisenstein unit roots.
The scalar and modulus interfaces state their assumptions explicitly.

Adapted from the zero-axiom Ouroboros clock spectrum core.
-/

set_option genInjectivity false
set_option warningAsError true
set_option maxRecDepth 8192

noncomputable section
@[expose] public section

namespace Omega.ClockZetaSpectrum

/-- Only the algebraic laws used in the scalar extension; they are parameters,
not globally postulated axioms. In particular this theorem can be instantiated
by any concrete integral domain once its constructive implementation is supplied. -/
structure ScalarDomain (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  add_assoc : ∀ a b c, (Omega.Eq (add (add a b) c) (add a (add b c)))
  add_comm : ∀ a b, (Omega.Eq (add a b) (add b a))
  mul_assoc : ∀ a b c, (Omega.Eq (mul (mul a b) c) (mul a (mul b c)))
  add_mul : ∀ a b c, (Omega.Eq (mul (add a b) c) (add (mul a c) (mul b c)))
  one_mul : ∀ a, (Omega.Eq (mul one a) (a))
  zero_product : ∀ a b, (Omega.Eq (mul a b) (zero)) → (Omega.Or ((Omega.Eq (a) (zero))) ((Omega.Eq
      (b) (zero))))

/-- Nonzero Koopman eigenvectors in the orbit-sum kernel force the exact
cyclotomic equation, without numerical approximation or spectral axioms. -/
theorem eigenvalue_cyclotomic {S R : Type} (d : ScalarDomain R)
    (step : S → S) (f : S → R) (lam : R)
    (heigen : ∀ s, (Omega.Eq (f (step s)) (d.mul lam (f s))))
    (hdiff : ∀ s, (Omega.Eq (d.add (d.add (f s) (f (step s)))
      (f (step (step s)))) (d.zero)))
    (s : S) (hnonzero : (Omega.Ne (f s) (d.zero))) :
    (Omega.Eq (d.add (d.add d.one lam) (d.mul lam lam)) (d.zero)) := by
  have h := hdiff s
  rw [heigen s, heigen (step s), heigen s] at h
  have hm : (Omega.Eq (d.mul (d.add (d.add d.one lam) (d.mul lam lam)) (f s)) (d.zero)) := by
    rw [d.add_mul, d.add_mul, d.one_mul, d.mul_assoc]
    exact h
  cases d.zero_product _ _ hm with
  | inl hp => exact hp
  | inr hz => exact False.elim (hnonzero hz)





theorem eigenvalue_cyclotomic_standard {S R : Type} (d : ScalarDomain R)
    (step : S → S) (f : S → R) (lam : R)
    (heigen : ∀ s, (Omega.Eq (f (step s)) (d.mul lam (f s))))
    (hdiff : ∀ s, (Omega.Eq (d.add (d.add (f s) (f (step s)))
      (f (step (step s)))) (d.zero)))
    (s : S) (hnonzero : (Omega.Ne (f s) (d.zero))) :
    (Omega.Eq (d.add (d.add (d.mul lam lam) lam) d.one) (d.zero)) := by
  rw [d.add_assoc, d.add_comm lam d.one, d.add_comm]
  exact eigenvalue_cyclotomic d step f lam heigen hdiff s hnonzero

/-- An abstract multiplicative modulus whose nonnegative unit has a unique
cube root. For the usual complex modulus the last condition is the elementary
strict monotonicity of cubing on nonnegative reals. No complex implementation
or real-completeness axiom is imported into this foundational kernel. -/
structure Modulus (R N : Type) (d : ScalarDomain R) where
  unit : N
  times : N → N → N
  norm : R → N
  norm_one : (Omega.Eq (norm d.one) (unit))
  norm_mul : ∀ a b, (Omega.Eq (norm (d.mul a b)) (times (norm a) (norm b)))
  cube_unit_unique : ∀ a, (Omega.Eq (times a (times a a)) (unit)) → (Omega.Eq (a) (unit))

theorem eigenvalue_cube_one {S R : Type} (d : ScalarDomain R)
    (cancel : ∀ a b x, (Omega.Ne (x) (d.zero)) → (Omega.Eq (d.mul a x) (d.mul b x)) → (Omega.Eq
        (a) (b)))
    (step : S → S) (order_three : ∀ s, (Omega.Eq (step (step (step s))) (s)))
    (f : S → R) (lam : R)
    (heigen : ∀ s, (Omega.Eq (f (step s)) (d.mul lam (f s))))
    (s : S) (hnonzero : (Omega.Ne (f s) (d.zero))) :
    (Omega.Eq (d.mul lam (d.mul lam lam)) (d.one)) := by
  apply cancel _ _ (f s) hnonzero
  rw [d.one_mul, d.mul_assoc, d.mul_assoc]
  have ht : (Omega.Eq (f (step (step (step s)))) (d.mul lam (d.mul lam (d.mul lam (f s))))) :=
    (heigen (step (step s))).trans
      ((congrArg (d.mul lam) (heigen (step s))).trans
        (congrArg (fun z => d.mul lam (d.mul lam z)) (heigen s)))
  exact ht.symm.trans (congrArg f (order_three s))

/-- The exact critical-circle conclusion, parameterized by a concrete modulus
implementation. Combined with `eigenvalue_cyclotomic`, this is the algebraic
and modulus interface needed for a later complex scalar extension. -/
theorem eigenvalue_unit_modulus {S R N : Type} (d : ScalarDomain R) (nu : Modulus R N d)
    (cancel : ∀ a b x, (Omega.Ne (x) (d.zero)) → (Omega.Eq (d.mul a x) (d.mul b x)) → (Omega.Eq
        (a) (b)))
    (step : S → S) (order_three : ∀ s, (Omega.Eq (step (step (step s))) (s)))
    (f : S → R) (lam : R)
    (heigen : ∀ s, (Omega.Eq (f (step s)) (d.mul lam (f s))))
    (s : S) (hnonzero : (Omega.Ne (f s) (d.zero))) : (Omega.Eq (nu.norm lam) (nu.unit)) := by
  apply nu.cube_unit_unique
  have h := congrArg nu.norm (eigenvalue_cube_one d cancel step order_three f lam heigen s hnonzero)
  rw [nu.norm_mul, nu.norm_mul, nu.norm_one] at h
  exact h

/-- Apply the scalar modulus theorem to the existing affine clock action. -/
theorem clock_eigenvalue_unit_modulus {R N : Type} (d : ScalarDomain R) (nu : Modulus R N d)
    (cancel : ∀ a b x, (Omega.Ne (x) (d.zero)) → (Omega.Eq (d.mul a x) (d.mul b x)) → (Omega.Eq
        (a) (b)))
    (c : ClosedWord.Word) (hc : c.IsClock) (f : ClosedWord.Point → R) (lam : R)
    (heigen : ∀ s, (Omega.Eq (f (c.act s)) (d.mul lam (f s))))
    (s : ClosedWord.Point) (hnonzero : (Omega.Ne (f s) (d.zero))) : (Omega.Eq (nu.norm lam)
        (nu.unit)) :=
  eigenvalue_unit_modulus d nu cancel c.act (ClosedWord.Word.act_cube hc)
    f lam heigen s hnonzero



open TernaryTensorBridge (Eisenstein)

/-- Addition in the existing integral Eisenstein coordinates. -/
noncomputable def eisensteinAdd (x y : Eisenstein) : Eisenstein :=
  ⟨(Omega.Int.add (x.fst) (y.fst)),(Omega.Int.add (x.snd) (y.snd))⟩

/-- The exact norm in the basis `1, ω`, where `ω² + ω + 1 = 0`. -/
noncomputable def eisensteinNormSquared (x : Eisenstein) : Int :=
  (Omega.Int.add ((Omega.Int.sub ((Omega.Int.mul (x.fst) (x.fst))) ((Omega.Int.mul (x.fst) (x.snd)
      )))) ((Omega.Int.mul (x.snd) (x.snd))))

inductive CyclotomicRoot where
  | positive | negative

noncomputable instance instDecidableEqCyclotomicRoot : Omega.DecidableEq CyclotomicRoot :=
  fun r => CyclotomicRoot.rec
    (motive := fun r => (s : CyclotomicRoot) → Omega.Decidable (Omega.Eq r s))
    (fun s => CyclotomicRoot.rec
      (motive := fun s => Omega.Decidable (Omega.Eq CyclotomicRoot.positive s))
      (Omega.Decidable.isTrue Omega.rfl)
      (Omega.Decidable.isFalse (fun h => CyclotomicRoot.noConfusion h)) s)
    (fun s => CyclotomicRoot.rec
      (motive := fun s => Omega.Decidable (Omega.Eq CyclotomicRoot.negative s))
      (Omega.Decidable.isFalse (fun h => CyclotomicRoot.noConfusion h))
      (Omega.Decidable.isTrue Omega.rfl) s) r

/-- The two primitive cube roots of unity in Eisenstein coordinates. -/
noncomputable def rootValue : CyclotomicRoot → Eisenstein
  | .positive => ⟨0,1⟩
  | .negative => ⟨(Omega.Int.neg (1)),(Omega.Int.neg (1))⟩

theorem concrete_root_cyclotomic (r : CyclotomicRoot) :
    (Omega.Eq (eisensteinAdd (eisensteinAdd (TernaryTensorBridge.times (rootValue r) (rootValue r))
      (rootValue r)) ⟨1,0⟩) (⟨0,0⟩)) := by cases r <;> rfl

theorem concrete_root_unit_circle (r : CyclotomicRoot) :
    (Omega.Eq (eisensteinNormSquared (rootValue r)) (1)) := by cases r <;> rfl

theorem concrete_root_nontrivial (r : CyclotomicRoot) : (Omega.Ne (rootValue r) (⟨1,0⟩)) := by
  cases r <;> exact Omega.of_decide_eq_true rfl

end Omega.ClockZetaSpectrum
