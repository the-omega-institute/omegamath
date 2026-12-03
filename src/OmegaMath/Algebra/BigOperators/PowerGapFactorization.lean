/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.BigOperators.RangeRing
public import OmegaMath.Algebra.QuadraticExt.Operations

/-!
Omega original.

The geometric factorization of a natural power
difference in an existing commutative ring with congruence. The only finite fold
is the existing sumRange; no inverse, norm, carrier, or positivity premise is used.
-/

noncomputable section
@[expose] public section

namespace Omega.PowerGapFactorization

open Polynomial

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)
variable (law : r.Laws)
include law

/-- 1-z^k=(1-z)*(1+z+...+z^(k-1)), including k=0. -/
theorem one_sub_pow (z : A) (k : Nat) :
    r.eqv (r.sub r.one (r.powNat z k))
      (r.mul (r.sub r.one z)
        (sumRange r.zero r.add (fun j => r.powNat z j) k)) :=
  Nat.rec (motive := fun k =>
    r.eqv (r.sub r.one (r.powNat z k))
      (r.mul (r.sub r.one z)
        (sumRange r.zero r.add (fun j => r.powNat z j) k)))
    (prove r law (Variables.cons z (Variables.nil r))
      (.sub .one .one) (.mul (.sub .one e0) .zero) rfl)
    (fun k ih =>
      let p := r.powNat z k
      let s := sumRange r.zero r.add (fun j => r.powNat z j) k
      let vars := Variables.cons z (.cons p (Variables.nil r))
      law.trans
        (prove r law vars (.sub .one (.mul e0 e1))
          (.add (.sub .one e1) (.mul (.sub .one e0) e1)) rfl)
        (law.trans (law.add_congr ih (law.refl (r.mul (r.sub r.one z) p)))
          (law.symm (law.mul_add (r.sub r.one z) s p)))) k

end Omega.PowerGapFactorization
