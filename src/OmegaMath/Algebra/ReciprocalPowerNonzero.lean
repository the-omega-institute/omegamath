/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Algebra.ReciprocalPowerMoments

/-!
Omega original.

Nonvanishing of the highest reciprocal-power moment from an explicit inverse witness
for its constant multiplier. No field, characteristic-zero, or scalar-count API is used.
-/

noncomputable section
@[expose] public section

namespace Omega.ReciprocalPowerMoments

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)
variable (law : r.Laws)

open SignedBinomial Polynomial

include law

/-- Four polynomial variables in order: c,d,p,q. -/
private theorem mul_four_reorder (c d p q : A) :
    r.eqv (r.mul (r.mul c p) (r.mul d q)) (r.mul (r.mul c d) (r.mul p q)) :=
  let vars := Variables.cons c (.cons d (.cons p (.cons q (Variables.nil r))))
  prove r law vars (.mul (.mul e0 e2) (.mul e1 e3))
    (.mul (.mul e0 e1) (.mul e2 e3)) rfl

private theorem pow_mul_pow_one (c d : A) (hcd : r.eqv (r.mul c d) r.one) (n : Nat) :
    r.eqv (r.mul (r.powNat c n) (r.powNat d n)) r.one :=
  Nat.rec (motive := fun n =>
    r.eqv (r.mul (r.powNat c n) (r.powNat d n)) r.one)
    (law.mul_one r.one)
    (fun n ih => law.trans (mul_four_reorder r law c d (r.powNat c n) (r.powNat d n))
      (law.trans (law.mul_congr hcd ih) (law.mul_one r.one))) n

/-- A nonzero reciprocal moment remains nonzero after the highest reciprocal-power
transformation, provided c has the displayed inverse witness d. -/
theorem reciprocal_power_diagonal_ne_zero (u q : Nat → A) (b c d : A)
    (hu : ∀ j, r.eqv (u j.succ) (r.add (u j) b))
    (hq : ∀ j, r.eqv (r.mul (u j) (q j)) r.one)
    (hcd : r.eqv (r.mul c d) r.one) (n l : Nat)
    (hs : Not (r.eqv (SignedPascal.B r (coefficient r) n q l) r.zero)) :
    Not (r.eqv
      (SignedPascal.B r (coefficient r) n
        (fun j => r.mul (q j) (r.powNat (r.sub c (u j)) n)) l)
      r.zero) :=
  let source := SignedPascal.B r (coefficient r) n q l
  let target := SignedPascal.B r (coefficient r) n
    (fun j => r.mul (q j) (r.powNat (r.sub c (u j)) n)) l
  let cp := r.powNat c n
  let dp := r.powNat d n
  have inversePower : r.eqv (r.mul dp cp) r.one :=
    law.trans (law.mul_comm dp cp) (pow_mul_pow_one r law c d hcd n)
  have cancel : r.eqv (r.mul dp (r.mul cp source)) source :=
    law.trans (law.symm (law.mul_assoc dp cp source))
      (law.trans (law.mul_congr inversePower (law.refl source)) (law.one_mul source))
  have recover : r.eqv (r.mul dp target) source :=
    law.trans (law.mul_congr (law.refl dp)
      (reciprocal_power_diagonal r law u q b c hu hq n l)) cancel
  fun ht => hs
    (law.trans (law.symm recover)
      (law.trans (law.mul_congr (law.refl dp) ht) (law.mul_zero dp)))

end Omega.ReciprocalPowerMoments
