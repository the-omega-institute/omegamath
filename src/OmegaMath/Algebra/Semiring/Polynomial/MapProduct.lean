/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Polynomial.Map

/-!
Omega original.

A homomorphism of semirings, applied to every entry of a coefficient list, respects sums and
products of polynomials.
-/

noncomputable section

@[expose] public section

namespace Omega.CoeffList

universe u v

variable {A : Type u} {B : Type v} {relation : A → A → Prop} {relation' : B → B → Prop}
variable {R : CommSemiringOps A relation} {S : CommSemiringOps B relation'}
variable (law : R.Laws) (lawS : S.Laws) {f : A → B} (hf : R.IsHom S f)
include law lawS hf

/-- The image of a sum of polynomials is the sum of the images. -/
theorem map_add (p q : List A) :
    Same S (List.map f (add R p q)) (add S (List.map f p) (List.map f q)) := fun k =>
  lawS.trans (coeff_map lawS hf (add R p q) k) (lawS.trans (hf.congr (coeff_add law p q k))
    (lawS.trans (hf.map_add _ _) (lawS.trans
      (lawS.add_congr (lawS.symm (coeff_map lawS hf p k)) (lawS.symm (coeff_map lawS hf q k)))
      (lawS.symm (coeff_add lawS (List.map f p) (List.map f q) k)))))

/-- The image of a product of polynomials is the product of the images. -/
theorem map_mul (p q : List A) :
    Same S (List.map f (mul R p q)) (mul S (List.map f p) (List.map f q)) :=
  List.rec (motive := fun p => Same S (List.map f (mul R p q))
      (mul S (List.map f p) (List.map f q))) (fun _ => lawS.refl S.zero)
    (fun a p ih k =>
      have scaled : S.eqv (coeff S (List.map f (smul R a q)) k)
          (coeff S (smul S (f a) (List.map f q)) k) :=
        lawS.trans (coeff_map lawS hf (smul R a q) k) (lawS.trans (hf.congr (coeff_smul law a q k))
          (lawS.trans (hf.map_mul a _) (lawS.trans
            (lawS.mul_congr (lawS.refl (f a)) (lawS.symm (coeff_map lawS hf q k)))
            (lawS.symm (coeff_smul lawS (f a) (List.map f q) k)))))
      have moved : S.eqv (coeff S (List.map f (List.cons R.zero (mul R p q))) k)
          (coeff S (List.cons S.zero (mul S (List.map f p) (List.map f q))) k) :=
        Nat.casesOn (motive := fun k => S.eqv
            (coeff S (List.map f (List.cons R.zero (mul R p q))) k)
            (coeff S (List.cons S.zero (mul S (List.map f p) (List.map f q))) k)) k
          hf.map_zero ih
      lawS.trans (map_add law lawS hf (smul R a q) (List.cons R.zero (mul R p q)) k)
        (lawS.trans (coeff_add lawS _ _ k) (lawS.trans (lawS.add_congr scaled moved)
          (lawS.symm (coeff_add lawS _ _ k))))) p

end Omega.CoeffList
