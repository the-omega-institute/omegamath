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
compared as signed rational rays, and signed rational unit quaternions with their group.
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

/-- At every base point `o` there are projective ternions `x` and `z` for which `[x, o, z]` and
`[z, o, x]` are different rational rays. -/
theorem groupAt_exists_noncommuting (o : ProjTernion) :
    Exists fun x => Exists fun z =>
      Not (heap.eqv ((heap.groupAt o).mul x z) ((heap.groupAt o).mul z x)) :=
  (heap_laws.noncommutative_iff o).mp
    (Exists.intro (ofNonzero pHalf (fun h => int_one_ne_zero h.left))
      (Exists.intro (ofNonzero p0 (fun h => int_one_ne_zero h.left))
        (Exists.intro (ofNonzero qHalf (fun h => int_one_ne_zero h.left))
          triad_noncommutative)))

/-- The group of projective ternions at any base point is not commutative. -/
theorem groupAt_noncommutative (o : ProjTernion) :
    Not (∀ x z, heap.eqv ((heap.groupAt o).mul x z) ((heap.groupAt o).mul z x)) :=
  fun comm => (groupAt_exists_noncommuting o).elim
    (fun x h => h.elim (fun z differ => differ (comm x z)))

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

/-- The group operations of the signed rational unit quaternions: the quaternion product, with
the conjugate as inverse. -/
def groupOps : GroupOps PythSpinor Equivalent := ⟨fun _ => one, mul, conj⟩

/-- The heap of signed rational unit quaternions is the heap `x · conj y · z` of their group. -/
theorem groupOps_heap : Eq groupOps.heap heap := rfl

private theorem triad_one (x z : PythSpinor) : Equivalent (triad x one z) (x.mul z) :=
  have num : Eq (x.num.mul Quaternion.one.conj) x.num :=
    (mul_scalar Int.one x.num).trans (scale_one x.num)
  have den : Eq (triad x one z).radius (x.mul z).radius :=
    (triad_radius x one z).trans
      ((congrArg (fun n : Nat => n.mul z.radius) (Nat.mul_one x.radius)).trans
        (mul_radius x z).symm)
  Eq.map₂ (fun (n : Nat) (q : Quaternion) => scale (Int.ofNat n) q) den.symm
    (congrArg (fun q : Quaternion => q.mul z.num) num)

private theorem conj_mul_self (a : PythSpinor) : Equivalent (a.conj.mul a) one :=
  let n := a.radius.mul a.radius
  have unit : Eq (scalar (Int.ofNat n)) (scale (Int.ofNat n) Quaternion.one) :=
    ((mul_scalar Int.one (scalar (Int.ofNat n))).trans (scale_one _)).symm.trans
      (scalar_mul (Int.ofNat n) Quaternion.one)
  equivalent_of_scaled (a.conj.mul a) one n
    ((conj_mul_eq_normSq a.num).trans
      ((congrArg (fun k : Nat => scalar (Int.ofNat k)) a.normSq_eq).trans unit))
    ((mul_radius a.conj a).trans (Nat.one_mul n).symm)

/-- Signed rational unit quaternions form a group under the quaternion product, with the
conjugate as inverse, signs included. -/
theorem groupOps_laws : groupOps.Laws :=
  have law := heap_laws
  have anchored := law.groupAt_laws one
  have same {x z : PythSpinor} : heap.eqv ((heap.groupAt one).mul x z) (x.mul z) := triad_one x z
  And.intro law.left (And.intro
    (fun _ _ _ _ h g =>
      law.trans (law.symm same) (law.trans (anchored.mul_congr h g) same))
    (And.intro
      (fun x y z => law.trans (law.symm same)
        (law.trans (anchored.mul_congr_left (law.symm same) z)
          (law.trans (anchored.mul_assoc x y z)
            (law.trans (anchored.mul_congr_right x same) same))))
      (And.intro (fun a => law.trans (law.symm same) (anchored.one_mul a)) conj_mul_self)))

end PythSpinor
end Omega
