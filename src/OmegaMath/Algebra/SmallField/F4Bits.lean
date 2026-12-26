/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.SmallField.F4

/-!
Omega original.

Bitwise operations on the field with four elements, read as pairs `(g, p)` of a high bit and a
low bit. The signed complement sends `(g, p)` to `(1 - p, 1 - g)`, exchanges "and" with "or",
and fixes exactly the elements whose two bits differ.
-/

noncomputable section

@[expose] public section

namespace Omega.F4

/-- Bitwise "and" of the two bits. -/
def meet (a b : F4) : F4 := ofBits (a.high.and b.high) (a.low.and b.low)

/-- Bitwise "or" of the two bits. -/
def join (a b : F4) : F4 := ofBits (a.high.or b.high) (a.low.or b.low)

/-- The signed complement, which sends the bits `(g, p)` to `(1 - p, 1 - g)`. -/
def complement (a : F4) : F4 := ofBits a.low.not a.high.not

/-- The signed complement is an involution. -/
theorem complement_complement (a : F4) : Eq a.complement.complement a :=
  F4.rec rfl rfl rfl rfl a

/-- The signed complement sends "and" to "or". -/
theorem complement_meet : ∀ a b : F4,
    Eq (a.meet b).complement (a.complement.join b.complement) :=
  eq_of_all₂ (f := fun a b => complement (meet a b))
    (g := fun a b => join (complement a) (complement b)) rfl

/-- The signed complement sends "or" to "and". -/
theorem complement_join : ∀ a b : F4,
    Eq (a.join b).complement (a.complement.meet b.complement) :=
  eq_of_all₂ (f := fun a b => complement (join a b))
    (g := fun a b => meet (complement a) (complement b)) rfl

private theorem absurd_beq {a b : F4} {p : Prop} (h : Eq (beq a b) .false) (e : Eq a b) : p :=
  False.elim (Bool.ne_false_of_eq_true ((beq_eq_true_iff a b).mpr e) h)

private theorem absurd_bool {p : Prop} (h : Eq Bool.false Bool.true) : p :=
  False.elim (Bool.ne_false_of_eq_true h rfl)

/-- The two bits are equal exactly for the codes zero and three. -/
theorem high_eq_low_iff (a : F4) : Iff (Eq a.high a.low) (Or (Eq a zero) (Eq a three)) :=
  Iff.intro
    (F4.rec (motive := fun a => Eq (high a) (low a) → Or (Eq a zero) (Eq a three))
      (fun _ => Or.inl rfl) absurd_bool (fun h => absurd_bool h.symm) (fun _ => Or.inr rfl) a)
    (Or.rec (fun h => Eq.subst (motive := fun a => Eq (high a) (low a)) h.symm rfl)
      (fun h => Eq.subst (motive := fun a => Eq (high a) (low a)) h.symm rfl))

/-- The two bits differ exactly for the codes one and two. -/
theorem high_ne_low_iff (a : F4) :
    Iff (Not (Eq a.high a.low)) (Or (Eq a one) (Eq a two)) :=
  Iff.intro
    (F4.rec (motive := fun a => Not (Eq (high a) (low a)) → Or (Eq a one) (Eq a two))
      (fun h => False.elim (h rfl)) (fun _ => Or.inl rfl) (fun _ => Or.inr rfl)
      (fun h => False.elim (h rfl)) a)
    (Or.rec (fun h => Eq.subst (motive := fun a => Not (Eq (high a) (low a))) h.symm absurd_bool)
      (fun h => Eq.subst (motive := fun a => Not (Eq (high a) (low a))) h.symm
        (fun e => absurd_bool e.symm)))

/-- The signed complement fixes an element exactly when its two bits differ. -/
theorem complement_eq_self_iff (a : F4) :
    Iff (Eq a.complement a) (Not (Eq a.high a.low)) :=
  F4.rec (motive := fun a => Iff (Eq (complement a) a) (Not (Eq (high a) (low a))))
    (Iff.intro (absurd_beq rfl) (fun h => False.elim (h rfl)))
    (Iff.intro (fun _ => absurd_bool) (fun _ => rfl))
    (Iff.intro (fun _ e => absurd_bool e.symm) (fun _ => rfl))
    (Iff.intro (absurd_beq rfl) (fun h => False.elim (h rfl))) a

/-- An element joined with its signed complement has both bits set exactly when its two bits
are equal. -/
theorem join_complement_eq_three_iff (a : F4) :
    Iff (Eq (a.join a.complement) three) (Eq a.high a.low) :=
  F4.rec (motive := fun a => Iff (Eq (join a (complement a)) three) (Eq (high a) (low a)))
    (Iff.intro (fun _ => rfl) (fun _ => rfl))
    (Iff.intro (absurd_beq rfl) absurd_bool)
    (Iff.intro (absurd_beq rfl) (fun e => absurd_bool e.symm))
    (Iff.intro (fun _ => rfl) (fun _ => rfl)) a

/-- An element met with its signed complement has both bits clear exactly when its two bits
are equal. -/
theorem meet_complement_eq_zero_iff (a : F4) :
    Iff (Eq (a.meet a.complement) zero) (Eq a.high a.low) :=
  F4.rec (motive := fun a => Iff (Eq (meet a (complement a)) zero) (Eq (high a) (low a)))
    (Iff.intro (fun _ => rfl) (fun _ => rfl))
    (Iff.intro (absurd_beq rfl) absurd_bool)
    (Iff.intro (absurd_beq rfl) (fun e => absurd_bool e.symm))
    (Iff.intro (fun _ => rfl) (fun _ => rfl)) a

end Omega.F4
