/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.Cycle
public import OmegaMath.Topology.Surface.SignedRange

/-!
Omega original.

The projective plane with one edge and one face. Both sides of the edge lie on the face and run in
the same direction, so the curl doubles the edge value.
-/

noncomputable section

@[expose] public section

namespace Omega.Multigraph

/-- One edge with the same face on both sides. -/
def oneFace : Multigraph (Fin Nat.zero.succ) (Fin Nat.zero.succ) where
  edges := Cycle.finEnumeration Nat.zero.succ
  test := Cycle.finTest Nat.zero.succ
  source := fun e => e
  target := fun e => e

/-- The sign minus on the edge. -/
def reversed (_ : Fin Nat.zero.succ) : Bool := .true

/-- The curl of the projective plane is twice the edge value, for every commutative coefficient
group. -/
theorem oneFace_curl {A : Type u} {relation : A → A → Prop} {G : GroupOps A relation}
    (law : G.CommLaws) (c : Fin Nat.zero.succ → A) (f : Fin Nat.zero.succ) :
    G.eqv (oneFace.signedCurl G reversed c f) (G.add (c f) (c f)) :=
  law.trans (law.sum_sub _ _ _)
    (law.trans (law.sub_congr (law.sum_same' oneFace.edges oneFace.test f c)
        (law.sum_same' oneFace.edges oneFace.test f (fun e => G.neg (c e))))
      (law.add_congr (law.refl _) (law.neg_neg _)))

/-- The face of the projective plane has no orientation. -/
theorem oneFace_not_orientable (f : Fin Nat.zero.succ) : Not (oneFace.Orientable reversed f) :=
  fun h => h.elim (fun ε orients =>
    have opposite (s : Bool) : Not (Eq s (times .true s)) :=
      Bool.rec (motive := fun s => Not (Eq s (times .true s)))
        (fun e => Bool.ne_false_of_eq_true e rfl)
        (fun e => Bool.ne_false_of_eq_true rfl e) s
    opposite (ε f) (orients f (.refl f)))

end Omega.Multigraph
