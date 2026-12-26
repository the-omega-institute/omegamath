/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Heap.Basic
public import OmegaMath.Algebra.Group.Operations
public import OmegaMath.Ternion.Heap.Spinor

/-!
Omega original.

Three instances of the abstract heap laws: groups compared by equality, projective ternions
compared as signed rational rays, and signed rational unit quaternions.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace AddGroup

variable {A : Type u} (G : AddGroup A)

/-- The operations of an additive group, written multiplicatively and compared by equality. -/
def toGroupOps : GroupOps A (@Eq A) := ⟨fun _ => G.zero, G.add, G.neg⟩

/-- A group whose laws are equalities satisfies the group laws up to a relation. -/
theorem toGroupOps_laws {G : AddGroup A} (laws : G.Laws) : G.toGroupOps.Laws :=
  And.intro
    (And.intro (fun _ => rfl) (And.intro (fun _ _ h => h.symm) (fun _ _ _ h g => h.trans g)))
    (And.intro (fun _ _ _ _ h g => Eq.map₂ G.add h g) laws)

end AddGroup

namespace Ternion.ProjTernion

/-- The heap of projective ternions, compared as signed rational rays. -/
def heap : Heap ProjTernion Equivalent := ⟨triad⟩

/-- Projective ternions satisfy the heap laws up to rational rays. -/
theorem heap_laws : heap.Laws :=
  And.intro
    (And.intro (fun a => RayEquiv.refl a.nonzero)
      (And.intro (fun _ _ => RayEquiv.symm) (fun _ _ _ => RayEquiv.trans)))
    (And.intro (fun _ _ _ _ _ _ => triad_congr)
      (And.intro (fun x z => triad_left_absorption x.rep z.rep x.nonzero z.nonzero)
        (And.intro (fun x z => triad_right_absorption x.rep z.rep x.nonzero z.nonzero)
          (fun x y z u v => triad_assoc x.rep y.rep z.rep u.rep v.rep
            x.nonzero y.nonzero z.nonzero u.nonzero v.nonzero))))

/-- The group of projective ternions at any base point is not commutative. -/
theorem groupAt_noncommutative (o : ProjTernion) :
    Not (∀ x z, heap.eqv ((heap.groupAt o).mul x z) ((heap.groupAt o).mul z x)) :=
  fun comm => triad_noncommutative ((heap_laws.tri_comm_iff o).mpr comm
    (ofNonzero pHalf (fun h => int_one_ne_zero h.left))
    (ofNonzero p0 (fun h => int_one_ne_zero h.left))
    (ofNonzero qHalf (fun h => int_one_ne_zero h.left)))

end Ternion.ProjTernion

namespace PythSpinor

open Quaternion

/-- The heap of signed rational unit quaternions, in which antipodes stay distinct. -/
def heap : Heap PythSpinor Equivalent := ⟨triad⟩

private theorem equivalent_trans {p q r : PythSpinor} (h : Equivalent p q)
    (g : Equivalent q r) : Equivalent p r :=
  have a := (equivalent_iff_coordinates p q).mp h
  have b := (equivalent_iff_coordinates q r).mp g
  (equivalent_iff_coordinates p r).mpr (And.intro (a.left.trans b.left)
    (And.intro (a.right.left.trans b.right.left)
      (And.intro (a.right.right.left.trans b.right.right.left)
        (a.right.right.right.trans b.right.right.right))))

private theorem triad_radius (p q r : PythSpinor) :
    Eq (triad p q r).radius ((p.radius.mul q.radius).mul r.radius) :=
  (mul_radius (p.mul q.conj) r).trans
    (congrArg (fun n : Nat => n.mul r.radius) (mul_radius p q.conj))

private theorem scale_triad (p q r : PythSpinor) (a b c : Quaternion) :
    Eq (scale (Int.ofNat (triad p q r).radius) (Ternion.triad a b c))
      (Ternion.triad (scale (Int.ofNat p.radius) a) (scale (Int.ofNat q.radius) b)
        (scale (Int.ofNat r.radius) c)) :=
  have product : Eq (Int.ofNat (triad p q r).radius)
      ((Int.ofNat r.radius).mul ((Int.ofNat p.radius).mul (Int.ofNat q.radius))) :=
    ((congrArg Int.ofNat (triad_radius p q r)).trans
      (Int.ofNat_mul_ofNat (p.radius.mul q.radius) r.radius).symm).trans
      ((congrArg (fun n : Int => n.mul (Int.ofNat r.radius))
        (Int.ofNat_mul_ofNat p.radius q.radius).symm).trans
        (Int.mul_comm ((Int.ofNat p.radius).mul (Int.ofNat q.radius)) (Int.ofNat r.radius)))
  (congrArg (fun k : Int => scale k (Ternion.triad a b c)) product).trans
    (Ternion.triad_scale a b c (Int.ofNat p.radius) (Int.ofNat q.radius)
      (Int.ofNat r.radius)).symm

private theorem triad_congr {a b c d e f : PythSpinor} (h : Equivalent a b)
    (g : Equivalent c d) (k : Equivalent e f) : Equivalent (triad a c e) (triad b d f) :=
  (scale_triad b d f a.num c.num e.num).trans
    ((Eq.map₂ (fun p q => Ternion.triad p q (scale (Int.ofNat f.radius) e.num)) h g).trans
      ((congrArg (Ternion.triad (scale (Int.ofNat a.radius) b.num)
          (scale (Int.ofNat c.radius) d.num)) k).trans
        (scale_triad a c e b.num d.num f.num).symm))

private theorem triad_left_absorption (p z : PythSpinor) : Equivalent (triad p p z) z :=
  equivalent_of_scaled (triad p p z) z (p.radius.mul p.radius)
    ((congrArg (fun a : Quaternion => a.mul z.num) (mul_conj_eq_normSq p.num)).trans
      ((scalar_mul (Int.ofNat p.num.normSq) z.num).trans
        (congrArg (fun n : Nat => scale (Int.ofNat n) z.num) p.normSq_eq)))
    ((triad_radius p p z).trans (Nat.mul_comm (p.radius.mul p.radius) z.radius))

private theorem triad_assoc (x y z u v : PythSpinor) :
    Equivalent (triad (triad x y z) u v) (triad x y (triad z u v)) :=
  let r := x.radius.mul y.radius
  have den : Eq (triad (triad x y z) u v).radius (triad x y (triad z u v)).radius :=
    (triad_radius (triad x y z) u v).trans
      ((congrArg (fun n : Nat => (n.mul u.radius).mul v.radius) (triad_radius x y z)).trans
        (((congrArg (fun n : Nat => n.mul v.radius) (Nat.mul_assoc r z.radius u.radius)).trans
          (Nat.mul_assoc r (z.radius.mul u.radius) v.radius)).trans
          ((congrArg r.mul (triad_radius z u v).symm).trans
            (triad_radius x y (triad z u v)).symm)))
  Eq.map₂ (fun (n : Nat) (q : Quaternion) => scale (Int.ofNat n) q) den.symm
    (Ternion.triad_assoc_eq x.num y.num z.num u.num v.num)

/-- Signed rational unit quaternions satisfy the heap laws, signs included. -/
theorem heap_laws : heap.Laws :=
  And.intro
    (And.intro (fun _ => rfl) (And.intro (fun _ _ h => h.symm) (fun _ _ _ => equivalent_trans)))
    (And.intro (fun _ _ _ _ _ _ => triad_congr)
      (And.intro triad_left_absorption
        (And.intro triad_right_absorption triad_assoc)))

end PythSpinor
end Omega
