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

Low Cayley-shaped powers over a commutative ring modulo congruence.
The proof uses the existing powNat, natural induction, and ring congruence only.
-/

noncomputable section
@[expose] public section

namespace Omega.CayleyMomentLowWeights

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)
variable (law : r.Laws)

open Polynomial

include law

/-- Four variables: separate a,b from the old factors x,y. -/
private theorem regroup (a b x y : A) :
    r.eqv (r.mul (r.mul a x) (r.mul b y)) (r.mul (r.mul a b) (r.mul x y)) :=
  let vars := Variables.cons a (.cons b (.cons x (.cons y (Variables.nil r))))
  prove r law vars (.mul (.mul e0 e2) (.mul e1 e3))
    (.mul (.mul e0 e1) (.mul e2 e3)) rfl

/-- The zero-node-power case needs only the product rule for natural powers. -/
private theorem power_product (u v : A) (s : Nat) :
    r.eqv (r.powNat (r.mul u v) s) (r.mul (r.powNat u s) (r.powNat v s)) :=
  Nat.rec (motive := fun s =>
    r.eqv (r.powNat (r.mul u v) s) (r.mul (r.powNat u s) (r.powNat v s)))
    (law.symm (law.mul_one r.one))
    (fun s ih =>
      law.trans (law.mul_congr (law.refl (r.mul u v)) ih)
        (law.symm (regroup r law u v (r.powNat u s) (r.powNat v s)))) s

/-- Three variables; the inverse witness removes u*q from the new multiplier. -/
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

/-- Three variables; two new v factors agree with two powNat recursion steps. -/
private theorem two_power_steps (v x p : A) :
    r.eqv (r.mul (r.mul v v) (r.mul x p)) (r.mul x (r.mul v (r.mul v p))) :=
  let vars := Variables.cons v (.cons x (.cons p (Variables.nil r)))
  prove r law vars (.mul (.mul e0 e0) (.mul e1 e2))
    (.mul e1 (.mul e0 (.mul e0 e2))) rfl

/-- For every k,s, the weight with k+s factors cancels the k reciprocal factors.
The induction on k retains every s in its motive; neither u nor v is divided out. -/
theorem weighted_low_power (u v q : A) (hq : r.eqv (r.mul u q) r.one) (k s : Nat) :
    r.eqv
      (r.mul (r.powNat (r.mul u v) (k.add s)) (r.powNat (r.mul v q) k))
      (r.mul (r.powNat u s) (r.powNat v ((k.add k).add s))) :=
  Nat.rec (motive := fun k => ∀ s,
    r.eqv
      (r.mul (r.powNat (r.mul u v) (k.add s)) (r.powNat (r.mul v q) k))
      (r.mul (r.powNat u s) (r.powNat v ((k.add k).add s))))
    (fun s =>
      Eq.subst (motive := fun degree =>
        r.eqv (r.mul (r.powNat (r.mul u v) degree) r.one)
          (r.mul (r.powNat u s) (r.powNat v degree)))
        (Nat.zero_add s).symm
        (law.trans (law.mul_one (r.powNat (r.mul u v) s)) (power_product r law u v s)))
    (fun k ih s =>
      have doubled : Eq (k.succ.add k.succ) (k.add k).succ.succ :=
        (Nat.succ_add k k.succ).trans (congrArg Nat.succ (Nat.add_succ k k))
      have degree : Eq ((k.succ.add k.succ).add s) ((k.add k).add s).succ.succ :=
        (congrArg (fun count : Nat => count.add s) doubled).trans
          ((Nat.succ_add (k.add k).succ s).trans
            (congrArg Nat.succ (Nat.succ_add (k.add k) s)))
      have normalized :
          r.eqv
            (r.mul (r.powNat (r.mul u v) (k.add s).succ)
              (r.powNat (r.mul v q) k.succ))
            (r.mul (r.powNat u s) (r.powNat v ((k.add k).add s).succ.succ)) :=
        law.trans
          (regroup r law (r.mul u v) (r.mul v q)
            (r.powNat (r.mul u v) (k.add s)) (r.powNat (r.mul v q) k))
          (law.trans (law.mul_congr (paired_multiplier r law u v q hq) (ih s))
            (two_power_steps r law v (r.powNat u s) (r.powNat v ((k.add k).add s))))
      have rightReindexed :
          r.eqv
            (r.mul (r.powNat (r.mul u v) (k.add s).succ)
              (r.powNat (r.mul v q) k.succ))
            (r.mul (r.powNat u s) (r.powNat v ((k.succ.add k.succ).add s))) :=
        Eq.subst (motive := fun exponent =>
          r.eqv
            (r.mul (r.powNat (r.mul u v) (k.add s).succ)
              (r.powNat (r.mul v q) k.succ))
            (r.mul (r.powNat u s) (r.powNat v exponent))) degree.symm normalized
      Eq.subst (motive := fun exponent =>
        r.eqv
          (r.mul (r.powNat (r.mul u v) exponent) (r.powNat (r.mul v q) k.succ))
          (r.mul (r.powNat u s) (r.powNat v ((k.succ.add k.succ).add s))))
        (Nat.succ_add k s).symm rightReindexed) k s

end Omega.CayleyMomentLowWeights
