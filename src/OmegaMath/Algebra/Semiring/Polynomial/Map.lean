/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Hasse

/-!
Omega original.

Change of coefficients. A homomorphism of semirings, applied to every entry of a coefficient list,
respects equality, values and divided-power derivatives.
-/

noncomputable section

@[expose] public section

namespace Omega.CoeffList

universe u v

variable {A : Type u} {B : Type v} {relation : A → A → Prop} {relation' : B → B → Prop}
variable {R : CommSemiringOps A relation} {S : CommSemiringOps B relation'}

/-- The value of a polynomial with mapped coefficients is the value computed with the map. -/
theorem eval_map (f : A → B) (p : List A) (y : B) :
    Eq (eval S (List.map f p) y) (aeval S f p y) :=
  List.rec (motive := fun p => Eq (eval S (List.map f p) y) (aeval S f p y)) rfl
    (fun a _ ih => congrArg (fun v => S.add (f a) (S.mul y v)) ih) p

variable (lawS : S.Laws) {f : A → B} (hf : R.IsHom S f)
include lawS hf

/-- The coefficients of a polynomial with mapped coefficients are the mapped coefficients. -/
theorem coeff_map (p : List A) (k : Nat) :
    S.eqv (coeff S (List.map f p) k) (f (coeff R p k)) :=
  List.rec (motive := fun p => ∀ k, S.eqv (coeff S (List.map f p) k) (f (coeff R p k)))
    (fun _ => lawS.symm hf.map_zero)
    (fun a _ ih k => Nat.rec (motive := fun k =>
        S.eqv (coeff S (List.map f (List.cons a _)) k) (f (coeff R (List.cons a _) k)))
      (lawS.refl (f a)) (fun k _ => ih k) k) p k

/-- Equal polynomials have equal images. -/
theorem map_congr {p q : List A} (h : Same R p q) : Same S (List.map f p) (List.map f q) :=
  fun k => lawS.trans (coeff_map lawS hf p k)
    (lawS.trans_symm (hf.congr (h k)) (coeff_map lawS hf q k))

/-- Divided-power derivatives commute with a homomorphism of the coefficients. -/
theorem hasse_map (law : R.Laws) (k : Nat) (p : List A) :
    Same S (hasse S k (List.map f p)) (List.map f (hasse R k p)) := fun i =>
  let n := Nat.binomial (i.add k) k
  lawS.trans (coeff_hasse lawS k (List.map f p) i)
    (lawS.trans (lawS.nsmul_congr n (coeff_map lawS hf p (i.add k)))
      (lawS.trans_symm (lawS.symm (hf.map_nsmul lawS n _))
        (lawS.trans (coeff_map lawS hf (hasse R k p) i) (hf.congr (coeff_hasse law k p i)))))

end Omega.CoeffList
