/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Algebra.NaturalSignedBinomialMoments
public import OmegaMath.Algebra.AffineReciprocal

/-!
Omega original.

Reciprocal powers of a constant minus an affine sequence in signed-binomial moments.
The reciprocal witnesses and affine recurrence are global pointwise hypotheses.
-/

noncomputable section
@[expose] public section

namespace Omega.ReciprocalPowerMoments

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)
variable (law : r.Laws)

open SignedBinomial Polynomial

include law

private theorem B_sub (n : Nat) (f g : Nat → A) (l : Nat) :
    r.eqv (SignedPascal.B r (coefficient r) n (fun j => r.sub (f j) (g j)) l)
      (r.sub (SignedPascal.B r (coefficient r) n f l)
        (SignedPascal.B r (coefficient r) n g l)) :=
  law.trans (sum_eq_iterDiff r law n (fun j => r.sub (f j) (g j)) l)
    (law.trans (FiniteDifferences.iterDiff_sub r law n f g l)
      (law.sub_congr (law.symm (sum_eq_iterDiff r law n f l))
        (law.symm (sum_eq_iterDiff r law n g l))))

private theorem B_scale (n : Nat) (a : A) (f : Nat → A) (l : Nat) :
    r.eqv (SignedPascal.B r (coefficient r) n (fun j => r.mul a (f j)) l)
      (r.mul a (SignedPascal.B r (coefficient r) n f l)) :=
  law.trans (sum_eq_iterDiff r law n (fun j => r.mul a (f j)) l)
    (law.trans (FiniteDifferences.iterDiff_scale r law n a f l)
      (law.mul_congr (law.refl a) (law.symm (sum_eq_iterDiff r law n f l))))

private theorem sub_zero (a : A) : r.eqv (r.sub a r.zero) a :=
  law.trans (law.add_congr (law.refl a) law.neg_zero) (law.add_zero a)

/-- Four polynomial variables in order: u,q,c,p. -/
private theorem product_step (u q c p : A) (hq : r.eqv (r.mul u q) r.one) :
    r.eqv (r.mul q (r.mul (r.sub c u) p))
      (r.sub (r.mul c (r.mul q p)) p) :=
  let vars := Variables.cons u (.cons q (.cons c (.cons p (Variables.nil r))))
  have expanded : r.eqv (r.mul q (r.mul (r.sub c u) p))
      (r.sub (r.mul c (r.mul q p)) (r.mul (r.mul u q) p)) :=
    prove r law vars (.mul e1 (.mul (.sub e2 e0) e3))
      (.sub (.mul e2 (.mul e1 e3)) (.mul (.mul e0 e1) e3)) rfl
  law.trans expanded
    (law.sub_congr (law.refl (r.mul c (r.mul q p)))
      (law.trans (law.mul_congr hq (law.refl p)) (law.one_mul p)))

/-- Three polynomial variables in order: c,u(j),b. -/
private theorem complement_affine (u : Nat → A) (b c : A)
    (hu : ∀ j, r.eqv (u j.succ) (r.add (u j) b)) (j : Nat) :
    r.eqv (r.sub c (u j.succ)) (r.add (r.sub c (u j)) (r.neg b)) :=
  let vars := Variables.cons c (.cons (u j) (.cons b (Variables.nil r)))
  law.trans (law.sub_congr (law.refl c) (hu j))
    (prove r law vars (.sub e0 (.add e1 e2)) (.add (.sub e0 e1) (.neg e2)) rfl)

private theorem affine_power_moment_zero (a : Nat → A) (b : A)
    (ha : ∀ j, r.eqv (a j.succ) (r.add (a j) b)) (m extra l : Nat) :
    r.eqv (SignedPascal.B r (coefficient r) (m.succ.add extra)
      (fun j => r.powNat (a j) m) l) r.zero :=
  let n := m.succ.add extra
  let f := fun j => r.powNat (a j) m
  let g := fun j => r.mul (r.powNat (a j) m) (r.powNat (a j) Nat.zero)
  have order : Eq n ((m.add Nat.zero).succ.add extra) :=
    congrArg (fun t : Nat => t.succ.add extra) (Nat.add_zero m).symm
  law.trans
    (SignedPascal.B_congr r law (coefficient r) n f g
      (fun j => law.symm (law.mul_one (r.powNat (a j) m))) l)
    (affine_bipow_sum_zero_of_order r law a a b b ha ha m Nat.zero extra n l order)

/-- If n=m+extra, multiplying the reciprocal by (c-u)^m contributes only c^m.
The proof is by m, with all extra orders and all starting indices in the motive. -/
theorem reciprocal_power (u q : Nat → A) (b c : A)
    (hu : ∀ j, r.eqv (u j.succ) (r.add (u j) b))
    (hq : ∀ j, r.eqv (r.mul (u j) (q j)) r.one) (m extra l : Nat) :
    r.eqv
      (SignedPascal.B r (coefficient r) (m.add extra)
        (fun j => r.mul (q j) (r.powNat (r.sub c (u j)) m)) l)
      (r.mul (r.powNat c m) (SignedPascal.B r (coefficient r) (m.add extra) q l)) :=
  Nat.rec (motive := fun m => ∀ extra l,
    r.eqv
      (SignedPascal.B r (coefficient r) (m.add extra)
        (fun j => r.mul (q j) (r.powNat (r.sub c (u j)) m)) l)
      (r.mul (r.powNat c m) (SignedPascal.B r (coefficient r) (m.add extra) q l)))
    (fun extra l =>
      law.trans
        (SignedPascal.B_congr r law (coefficient r) (Nat.zero.add extra)
          (fun j => r.mul (q j) (r.powNat (r.sub c (u j)) Nat.zero)) q
          (fun j => law.mul_one (q j)) l)
        (law.symm (law.one_mul (SignedPascal.B r (coefficient r) (Nat.zero.add extra) q l))))
    (fun m ih extra l =>
      let n := m.succ.add extra
      let a := fun j => r.sub c (u j)
      let old := fun j => r.mul (q j) (r.powNat (a j) m)
      let power := fun j => r.powNat (a j) m
      let next := fun j => r.mul (q j) (r.powNat (a j) m.succ)
      have ha : ∀ j, r.eqv (a j.succ) (r.add (a j) (r.neg b)) :=
        complement_affine r law u b c hu
      have index : Eq (m.add extra.succ) n :=
        (Nat.add_succ m extra).trans (Nat.succ_add m extra).symm
      have ihAt :
          r.eqv (SignedPascal.B r (coefficient r) n old l)
            (r.mul (r.powNat c m) (SignedPascal.B r (coefficient r) n q l)) :=
        Eq.subst (motive := fun order =>
          r.eqv (SignedPascal.B r (coefficient r) order old l)
            (r.mul (r.powNat c m) (SignedPascal.B r (coefficient r) order q l)))
          index (ih extra.succ l)
      have powerZero : r.eqv (SignedPascal.B r (coefficient r) n power l) r.zero :=
        affine_power_moment_zero r law a (r.neg b) ha m extra l
      law.trans
        (SignedPascal.B_congr r law (coefficient r) n next
          (fun j => r.sub (r.mul c (old j)) (power j))
          (fun j => product_step r law (u j) (q j) c (r.powNat (a j) m) (hq j)) l)
        (law.trans (B_sub r law n (fun j => r.mul c (old j)) power l)
          (law.trans (law.sub_congr (B_scale r law n c old l) powerZero)
            (law.trans (sub_zero r law (r.mul c (SignedPascal.B r (coefficient r) n old l)))
              (law.trans (law.mul_congr (law.refl c) ihAt)
                (law.symm (law.mul_assoc c (r.powNat c m)
                  (SignedPascal.B r (coefficient r) n q l)))))))) m extra l

/-- The equal-order case used for the highest reciprocal power. -/
theorem reciprocal_power_diagonal (u q : Nat → A) (b c : A)
    (hu : ∀ j, r.eqv (u j.succ) (r.add (u j) b))
    (hq : ∀ j, r.eqv (r.mul (u j) (q j)) r.one) (m l : Nat) :
    r.eqv
      (SignedPascal.B r (coefficient r) m
        (fun j => r.mul (q j) (r.powNat (r.sub c (u j)) m)) l)
      (r.mul (r.powNat c m) (SignedPascal.B r (coefficient r) m q l)) :=
  Eq.subst (motive := fun order =>
    r.eqv
      (SignedPascal.B r (coefficient r) order
        (fun j => r.mul (q j) (r.powNat (r.sub c (u j)) m)) l)
      (r.mul (r.powNat c m) (SignedPascal.B r (coefficient r) order q l)))
    (Nat.add_zero m) (reciprocal_power r law u q b c hu hq m Nat.zero l)

end Omega.ReciprocalPowerMoments
