/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Group.Constructions
public import OmegaMath.Combinatorics.BooleanColoringParity

/-!
Omega original.

Signs acting on a commutative group. The bit true stands for the sign minus, and signs multiply
by exclusive or.
-/

noncomputable section

@[expose] public section

namespace Omega.GroupOps

variable {A : Type u} {relation : A → A → Prop} (G : GroupOps A relation)

/-- An element with a sign: the bit false keeps it and the bit true takes its negative. -/
def signed (s : Bool) (a : A) : A := Bool.rec (motive := fun _ => A) a (G.neg a) s

namespace CommLaws

variable {G} (law : G.CommLaws)
include law

/-- Giving a sign is a homomorphism. -/
theorem signed_isHom (s : Bool) : G.IsHom G (G.signed s) :=
  Bool.rec (motive := fun s => G.IsHom G (G.signed s))
    (And.intro (fun _ _ h => h) (fun _ _ => law.refl _))
    (And.intro (fun _ _ => law.neg_congr) law.neg_add_distrib) s

/-- Related elements with the same sign are related. -/
theorem signed_congr (s : Bool) {a b : A} (h : G.eqv a b) :
    G.eqv (G.signed s a) (G.signed s b) := (law.signed_isHom s).congr h

/-- Zero with any sign is zero. -/
theorem signed_zero (s : Bool) : G.eqv (G.signed s G.zero) G.zero :=
  (law.signed_isHom s).map_zero law law

/-- Giving two signs is giving their product. -/
theorem signed_signed (s t : Bool) (a : A) :
    G.eqv (G.signed s (G.signed t a)) (G.signed (BooleanColoringParity.xor s t) a) :=
  Bool.rec (motive := fun s => G.eqv (G.signed s (G.signed t a))
      (G.signed (BooleanColoringParity.xor s t) a))
    (Bool.rec (motive := fun t => G.eqv (G.signed .false (G.signed t a))
      (G.signed (BooleanColoringParity.xor .false t) a)) (law.refl _) (law.refl _) t)
    (Bool.rec (motive := fun t => G.eqv (G.signed .true (G.signed t a))
      (G.signed (BooleanColoringParity.xor .true t) a)) (law.refl _) (law.neg_neg a) t) s

/-- Giving the same sign twice changes nothing. -/
theorem signed_twice (s : Bool) (a : A) : G.eqv (G.signed s (G.signed s a)) a :=
  Bool.rec (motive := fun s => G.eqv (G.signed s (G.signed s a)) a) (law.refl _) (law.neg_neg a) s

/-- An element minus itself with any sign is a double. -/
theorem isDouble_sub_signed (s : Bool) (x : A) : G.IsDouble (G.sub x (G.signed s x)) :=
  Bool.rec (motive := fun s => G.IsDouble (G.sub x (G.signed s x)))
    (Exists.intro G.zero (law.trans (law.sub_self x) (law.symm (law.zero_add G.zero))))
    (Exists.intro x (law.add_congr (law.refl x) (law.neg_neg x))) s

end CommLaws

end Omega.GroupOps
