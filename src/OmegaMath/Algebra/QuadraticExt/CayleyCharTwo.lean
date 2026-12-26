/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.QuadraticExt.CayleyMap

/-!
Omega original.

The Cayley map over the field with two elements, where both exceptional clauses of the kernel and
range theorems matter: conjugation is the identity exactly when `b = 0`.
-/

noncomputable section

@[expose] public section

namespace Omega.QuadPoly.CharTwo

/-- The field operations on the Booleans: exclusive or, "and", and the identity as negation and
as inverse. -/
def field : FieldOps Bool Eq where
  ring :=
    { constant := fun k => k
      add := fun a b => Bool.rec b (Bool.rec .true .false b) a
      mul := fun a b => Bool.rec .false b a
      neg := fun a => a }
  inv := fun a => a

private theorem false_ne_true (h : Eq Bool.false Bool.true) : False :=
  Eq.subst (motive := fun t => Bool.rec True False t) h True.intro

/-- The Booleans with these operations are a field. -/
theorem fieldLaws : field.Laws where
  ring := CommRingOps.Laws.intro (r := field.ring) Eq.refl Eq.symm Eq.trans
    (Eq.map₂ field.ring.add) (Eq.map₂ field.ring.mul) (fun h => h)
    (Bool.rec (Bool.rec rfl rfl) (Bool.rec rfl rfl))
    (Bool.rec (fun _ _ => rfl) (Bool.rec (fun _ => rfl) (Bool.rec rfl rfl)))
    (Bool.rec rfl rfl) (Bool.rec rfl rfl)
    (Bool.rec (Bool.rec rfl rfl) (Bool.rec rfl rfl))
    (Bool.rec (fun _ _ => rfl) (fun _ _ => rfl)) (Bool.rec rfl rfl) (Bool.rec rfl rfl)
    (Bool.rec (fun _ _ => rfl) (fun _ _ => rfl))
  inv_congr := fun h => h
  one_ne_zero := fun h => false_ne_true h.symm
  mul_inv := fun {x} => Bool.rec (motive := fun x => Not (Eq x .false) →
    Eq (field.ring.mul x x) .true) (fun h => False.elim (h rfl)) (fun _ => rfl) x

/-- Every Boolean is either zero or nonzero. -/
theorem decidableZero : field.ring.DecidableZero :=
  Bool.rec (Or.inl rfl) (Or.inr (fun h => false_ne_true h.symm))

/-- Over the field with two elements the kernel of the Cayley map consists of the nonzero scalars
exactly when `b = 1`. -/
theorem ker_eq_scalars_iff (b c : Bool) :
    Iff (∀ z : QuadPoly Bool b c, IsUnit field.ring z →
        Iff (Equivalent field.ring (cayley field z) (one field.ring))
          (Exists fun s => And (Not (Eq s Bool.false))
            (Equivalent field.ring z (ofScalar field.ring s))))
      (Eq b .true) :=
  let criterion := cayley_ker_eq_scalars_iff (b := b) (c := c) fieldLaws decidableZero
  Iff.intro
    (fun h => Bool.rec (motive := fun t => Eq b t → Eq b .true)
      (fun hb => False.elim (criterion.mp h (And.intro rfl hb))) (fun hb => hb) b rfl)
    (fun hb => criterion.mpr (fun h => false_ne_true (h.right.symm.trans hb)))

/-- Over the field with two elements the Cayley map reaches every element of norm one exactly when
`b = 1`. For `b = 0` the coefficient `c` is a square and `1 + c + t` is missed. -/
theorem surjective_iff (b c : Bool) :
    Iff (∀ w : QuadPoly Bool b c, Eq (norm field.ring w) .true →
        Exists fun z => And (IsUnit field.ring z) (Equivalent field.ring (cayley field z) w))
      (Eq b .true) :=
  let criterion := cayley_surjective_iff (b := b) (c := c) fieldLaws decidableZero
  have disc : Eq (discriminant field.ring b c) b :=
    Bool.rec (motive := fun b => Eq (discriminant field.ring b c) b) rfl rfl b
  have root : Eq (field.ring.square c) c :=
    Bool.rec (motive := fun c => Eq (field.ring.square c) c) rfl rfl c
  Iff.intro
    (fun h => (criterion.mp h).elim
      (fun hd => Bool.rec (motive := fun t => Eq b t → Eq b .true)
        (fun hb => False.elim (hd (disc.trans hb))) (fun hb => hb) b rfl)
      (fun g => False.elim (g.right (Exists.intro c root))))
    (fun hb => criterion.mpr (Or.inl (fun hd => false_ne_true ((hd.symm.trans disc).trans hb))))

end Omega.QuadPoly.CharTwo
