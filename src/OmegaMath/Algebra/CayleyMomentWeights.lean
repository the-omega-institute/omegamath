/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Algebra.QuadraticExt.Operations

/-!
Omega original.

Pointwise cancellation connecting a norm-shaped weight and a Cayley-shaped power.
-/

noncomputable section
@[expose] public section

namespace Omega.CayleyMomentWeights

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)
variable (law : r.Laws)

open Polynomial

include law

/-- Three polynomial variables u,v,q; only u*q=1 is used. -/
private theorem paired_multiplier (u v q : A) (hq : r.eqv (r.mul u q) r.one) :
    r.eqv (r.mul (r.mul u v) (r.mul v q)) (r.mul v v) :=
  let vars := Variables.cons u (.cons v (.cons q (Variables.nil r)))
  have rearranged :
      r.eqv (r.mul (r.mul u v) (r.mul v q))
        (r.mul (r.mul u q) (r.mul v v)) :=
    prove r law vars (.mul (.mul e0 e1) (.mul e1 e2))
      (.mul (.mul e0 e2) (.mul e1 e1)) rfl
  law.trans rearranged
    (law.trans (law.mul_congr hq (law.refl (r.mul v v))) (law.one_mul (r.mul v v)))

/-- Four polynomial variables a,b,x,y; separate the new factors from the old powers. -/
private theorem regroup (a b x y : A) :
    r.eqv (r.mul (r.mul a x) (r.mul b y)) (r.mul (r.mul a b) (r.mul x y)) :=
  let vars := Variables.cons a (.cons b (.cons x (.cons y (Variables.nil r))))
  prove r law vars (.mul (.mul e0 e2) (.mul e1 e3))
    (.mul (.mul e0 e1) (.mul e2 e3)) rfl

/-- Three polynomial variables v,q,p; the two new v factors match two powNat steps. -/
private theorem two_power_steps (v q p : A) :
    r.eqv (r.mul (r.mul v v) (r.mul q p)) (r.mul q (r.mul v (r.mul v p))) :=
  let vars := Variables.cons v (.cons q (.cons p (Variables.nil r)))
  prove r law vars (.mul (.mul e0 e0) (.mul e1 e2))
    (.mul e1 (.mul e0 (.mul e0 e2))) rfl

/-- Pointwise weighted-power cancellation, at every natural m.
The exponent (m+m)+1 is explicit. No nonzero hypothesis on v is needed. -/
theorem weighted_power (u v q : A) (hq : r.eqv (r.mul u q) r.one) (m : Nat) :
    r.eqv
      (r.mul (r.powNat (r.mul u v) m) (r.powNat (r.mul v q) m.succ))
      (r.mul q (r.powNat v (m.add m).succ)) :=
  Nat.rec (motive := fun m =>
    r.eqv
      (r.mul (r.powNat (r.mul u v) m) (r.powNat (r.mul v q) m.succ))
      (r.mul q (r.powNat v (m.add m).succ)))
    (let vars := Variables.cons v (.cons q (Variables.nil r))
     prove r law vars (.mul .one (.mul (.mul e0 e1) .one))
       (.mul e1 (.mul e0 .one)) rfl)
    (fun m ih =>
      have index : Eq (m.succ.add m.succ).succ (m.add m).succ.succ.succ :=
        congrArg Nat.succ
          ((Nat.succ_add m m.succ).trans (congrArg Nat.succ (Nat.add_succ m m)))
      have normalized :
          r.eqv
            (r.mul (r.powNat (r.mul u v) m.succ)
              (r.powNat (r.mul v q) m.succ.succ))
            (r.mul q (r.powNat v (m.add m).succ.succ.succ)) :=
        law.trans
          (regroup r law (r.mul u v) (r.mul v q)
            (r.powNat (r.mul u v) m) (r.powNat (r.mul v q) m.succ))
          (law.trans (law.mul_congr (paired_multiplier r law u v q hq) ih)
            (two_power_steps r law v q (r.powNat v (m.add m).succ)))
      Eq.subst (motive := fun exponent =>
        r.eqv
          (r.mul (r.powNat (r.mul u v) m.succ)
            (r.powNat (r.mul v q) m.succ.succ))
          (r.mul q (r.powNat v exponent))) index.symm normalized) m

end Omega.CayleyMomentWeights
