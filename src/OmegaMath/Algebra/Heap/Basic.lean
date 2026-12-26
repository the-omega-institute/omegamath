/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Group.Relational

/-!
Omega original.

Heaps up to an equivalence relation. Fixing any point of a heap as the unit gives a group, a
heap is exactly the ternary form `x · y⁻¹ · z` of a group, and changing the base point is a
group isomorphism.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- A ternary operation on elements compared by `relation`. -/
structure Heap (A : Type u) (relation : A → A → Prop) where
  tri : A → A → A → A

namespace GroupOps

/-- The ternary operation `x · y⁻¹ · z` of a group. -/
def heap {A : Type u} {relation : A → A → Prop} (G : GroupOps A relation) : Heap A relation :=
  ⟨fun x y z => G.mul (G.mul x (G.inv y)) z⟩

end GroupOps

namespace Heap

variable {A : Type u} {relation : A → A → Prop} (H : Heap A relation)

/-- The relation by which points are compared. -/
def eqv (_ : Heap A relation) : A → A → Prop := relation

/-- The heap laws up to `relation`: the relation is an equivalence that the ternary operation
respects, `[x, x, z] = z`, `[x, z, z] = x`, and `[[x, y, z], u, v] = [x, y, [z, u, v]]`. -/
def Laws : Prop :=
  And (And (∀ a, H.eqv a a)
      (And (∀ a b, H.eqv a b → H.eqv b a) (∀ a b c, H.eqv a b → H.eqv b c → H.eqv a c)))
    (And (∀ a b c d e f, H.eqv a b → H.eqv c d → H.eqv e f →
        H.eqv (H.tri a c e) (H.tri b d f))
      (And (∀ x z, H.eqv (H.tri x x z) z)
        (And (∀ x z, H.eqv (H.tri x z z) x)
          (∀ x y z u v, H.eqv (H.tri (H.tri x y z) u v) (H.tri x y (H.tri z u v))))))

/-- The operations of the group at the base point `o`: the product is `[x, o, z]`, the unit is
`o`, and the inverse is `[o, x, o]`. -/
def groupAt (o : A) : GroupOps A relation :=
  ⟨fun _ => o, fun x z => H.tri x o z, fun x => H.tri o x o⟩

/-- The change of base point from `o` to `p`, sending `x` to `[x, o, p]`. -/
def baseChange (o p x : A) : A := H.tri x o p

namespace Laws

variable {H} (law : H.Laws)
include law

/-- Every point is related to itself. -/
theorem refl (a : A) : H.eqv a a := law.left.left a

/-- The comparison of points is symmetric. -/
theorem symm {a b : A} (h : H.eqv a b) : H.eqv b a := law.left.right.left a b h

/-- The comparison of points is transitive. -/
theorem trans {a b c : A} (h : H.eqv a b) (g : H.eqv b c) : H.eqv a c :=
  law.left.right.right a b c h g

/-- The ternary operation sends related arguments to related values. -/
theorem tri_congr {a b c d e f : A} (h : H.eqv a b) (g : H.eqv c d) (k : H.eqv e f) :
    H.eqv (H.tri a c e) (H.tri b d f) :=
  law.right.left a b c d e f h g k

/-- Equal first and second arguments cancel. -/
theorem tri_self_left (x z : A) : H.eqv (H.tri x x z) z := law.right.right.left x z

/-- Equal second and third arguments cancel. -/
theorem tri_self_right (x z : A) : H.eqv (H.tri x z z) x := law.right.right.right.left x z

/-- The ternary operation is associative across its outer arguments. -/
theorem tri_assoc (x y z u v : A) :
    H.eqv (H.tri (H.tri x y z) u v) (H.tri x y (H.tri z u v)) :=
  law.right.right.right.right x y z u v

/-- Related first arguments give related values. -/
theorem tri_congr_left {a b : A} (h : H.eqv a b) (y z : A) :
    H.eqv (H.tri a y z) (H.tri b y z) :=
  law.tri_congr h (law.refl y) (law.refl z)

/-- Related third arguments give related values. -/
theorem tri_congr_right (x y : A) {a b : A} (h : H.eqv a b) :
    H.eqv (H.tri x y a) (H.tri x y b) :=
  law.tri_congr (law.refl x) (law.refl y) h

/-- A repeated intermediate point cancels: `[[x, y, p], p, z] = [x, y, z]`. -/
theorem tri_comp (x y p z : A) : H.eqv (H.tri (H.tri x y p) p z) (H.tri x y z) :=
  law.trans (law.tri_assoc x y p p z) (law.tri_congr_right x y (law.tri_self_left p z))

/-- Fixing any point of a heap as the unit gives a group, with product `[x, o, z]` and inverse
`[o, x, o]`. -/
theorem groupAt_laws (o : A) : (H.groupAt o).Laws :=
  And.intro law.left (And.intro
    (fun _ _ _ _ h g => law.tri_congr h (law.refl o) g) (And.intro
      (fun x y z => law.tri_assoc x o y o z) (And.intro
        (fun z => law.tri_self_left o z)
        (fun x => law.trans (law.tri_comp o x o x) (law.tri_self_right o x)))))

/-- At every base point `o` the ternary operation is `x · y⁻¹ · z` in the group at `o`. -/
theorem tri_eq_mul_inv_mul (o x y z : A) :
    H.eqv (H.tri x y z)
      ((H.groupAt o).mul ((H.groupAt o).mul x ((H.groupAt o).inv y)) z) :=
  have shift : H.eqv (H.tri x o (H.tri o y o)) (H.tri x y o) :=
    law.trans (law.symm (law.tri_assoc x o o y o))
      (law.tri_congr_left (law.tri_self_right x o) y o)
  law.symm (law.trans (law.tri_congr_left shift o z) (law.tri_comp x y o z))

/-- Changing the base point from `o` to `p` is an isomorphism from the group at `o` to the group
at `p`, and changing back from `p` to `o` is its inverse. -/
theorem baseChange_isIso (o p : A) :
    (H.groupAt o).IsIso (H.groupAt p) (H.baseChange o p) (H.baseChange p o) :=
  have back (o p x : A) : H.eqv (H.tri (H.tri x o p) p o) x :=
    law.trans (law.tri_comp x o p o) (law.tri_self_right x o)
  And.intro
    (And.intro (fun _ _ h => law.tri_congr_left h o p) (fun _ _ h => law.tri_congr_left h p o))
    (And.intro
      (fun x y => law.trans (law.tri_assoc x o y o p)
        (law.symm (law.tri_comp x o p (H.tri y o p))))
      (And.intro (back o p) (back p o)))

/-- Changes of base point compose: going from `o` to `p` and then to `q` is going from `o` to
`q`. -/
theorem baseChange_comp (o p q x : A) :
    H.eqv (H.baseChange p q (H.baseChange o p x)) (H.baseChange o q x) :=
  law.tri_comp x o p q

/-- The ternary operation is symmetric in its outer arguments exactly when the group at one
given base point is commutative. -/
theorem tri_comm_iff (o : A) :
    Iff (∀ x y z, H.eqv (H.tri x y z) (H.tri z y x))
      (∀ x z, H.eqv ((H.groupAt o).mul x z) ((H.groupAt o).mul z x)) :=
  Iff.intro (fun comm x z => comm x o z) (fun comm x y z =>
    have insert (a c : A) : H.eqv (H.tri a y c) (H.tri a o (H.tri o y c)) :=
      law.symm (law.trans (law.symm (law.tri_assoc a o o y c))
        (law.tri_congr_left (law.tri_self_right a o) y c))
    have swap : H.eqv (H.tri (H.tri o y z) o x) (H.tri (H.tri o y x) o z) :=
      law.trans (law.tri_assoc o y z o x)
        (law.trans (law.tri_congr_right o y (comm z x))
          (law.symm (law.tri_assoc o y x o z)))
    law.trans (insert x z) (law.trans (comm x (H.tri o y z))
      (law.trans swap (law.trans (comm (H.tri o y x) z) (law.symm (insert z x))))))

end Laws

/-- A ternary operation that agrees with `x · y⁻¹ · z` for some group satisfies the heap
laws. -/
theorem laws_of_group (G : GroupOps A relation) (law : G.Laws)
    (same : ∀ x y z, H.eqv (H.tri x y z) (G.heap.tri x y z)) : H.Laws :=
  have congr {a b c d e f : A} (h : G.eqv a b) (g : G.eqv c d) (k : G.eqv e f) :
      G.eqv (G.heap.tri a c e) (G.heap.tri b d f) :=
    law.mul_congr (law.mul_congr h (law.inv_congr g)) k
  And.intro law.left (And.intro
    (fun a b c d e f h g k =>
      law.trans (same a c e) (law.trans (congr h g k) (law.symm (same b d f))))
    (And.intro
      (fun x z => law.trans (same x x z)
        (law.trans (law.mul_congr_left (law.mul_inv x) z) (law.one_mul z)))
      (And.intro
        (fun x z => law.trans (same x z z) (law.inv_mul_cancel_right x z))
        (fun x y z u v =>
          let w := G.mul x (G.inv y)
          have regroup : G.eqv (G.mul (G.mul (G.mul w z) (G.inv u)) v)
              (G.mul w (G.mul (G.mul z (G.inv u)) v)) :=
            law.trans (law.mul_congr_left (law.mul_assoc w z (G.inv u)) v)
              (law.mul_assoc w (G.mul z (G.inv u)) v)
          law.trans (same (H.tri x y z) u v)
            (law.trans (congr (same x y z) (law.refl u) (law.refl v))
              (law.trans regroup (law.symm
                (law.trans (same x y (H.tri z u v))
                  (congr (law.refl x) (law.refl y) (same z u v))))))))))

/-- On a carrier with a chosen point, a ternary operation satisfies the heap laws exactly when
it is `x · y⁻¹ · z` for some group with that point as its unit. -/
theorem laws_iff_group (o : A) :
    Iff H.Laws (Exists fun G : GroupOps A relation => And G.Laws
      (And (G.eqv G.one o) (∀ x y z, H.eqv (H.tri x y z) (G.heap.tri x y z)))) :=
  Iff.intro
    (fun law => Exists.intro (H.groupAt o)
      (And.intro (law.groupAt_laws o) (And.intro (law.refl o) (law.tri_eq_mul_inv_mul o))))
    (fun form => form.elim (fun G h => H.laws_of_group G h.left h.right.right))

end Heap

/-- The ternary operation `x · y⁻¹ · z` of a group satisfies the heap laws. -/
theorem GroupOps.Laws.heap_laws {A : Type u} {relation : A → A → Prop}
    {G : GroupOps A relation} (law : G.Laws) : G.heap.Laws :=
  G.heap.laws_of_group G law (fun x y z => law.refl (G.heap.tri x y z))

/-- The heap of a group, with the unit as base point, has the products of that group. -/
theorem GroupOps.Laws.heap_groupAt_one {A : Type u} {relation : A → A → Prop}
    {G : GroupOps A relation} (law : G.Laws) (x z : A) :
    G.eqv ((G.heap.groupAt G.one).mul x z) (G.mul x z) :=
  law.mul_congr_left
    (law.trans (law.mul_congr_right x law.inv_one) (law.mul_one x)) z

end Omega
