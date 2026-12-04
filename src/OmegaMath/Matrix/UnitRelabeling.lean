/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMathlib.Logic.Function.Defs

/-!
Omega original.

A matrix unit is identified by its row and column. Its nonzero product relation
determines every multiplication, since a pair with unequal inner indices has
product zero. For finite indices the automorphism formula below is the one in
Kumar and Krishna, *Affine Near-Semirings over Brandt Semigroups*, Proposition 2.1
(https://arxiv.org/abs/1301.6438). The construction here allows arbitrary index types.
-/

@[expose] public section

namespace Omega.MatrixUnit

variable {A : Type u} {B : Type v}

abbrev Slot (A : Type u) := Prod A A

/-- The product of the first two units is the third, a nonzero unit. -/
def ProductIs (a b c : Slot A) : Prop :=
  And (Eq a.2 b.1) (And (Eq c.1 a.1) (Eq c.2 b.2))

/-- The nonzero elementary products all go to the corresponding products. -/
def PreservesProducts (f : Slot A → Slot B) : Prop :=
  ∀ i j k : A, ProductIs (f ⟨i,j⟩) (f ⟨j,k⟩) (f ⟨i,k⟩)

/-- Recover the index map from the row of each diagonal image. -/
def indexMap (f : Slot A → Slot B) (i : A) : B := (f ⟨i,i⟩).1

def reindex (g : A → B) (a : Slot A) : Slot B := ⟨g a.1, g a.2⟩

private theorem pair_eq {a b : Slot A} (row : Eq a.1 b.1) (col : Eq a.2 b.2) : Eq a b :=
  (congrArg (fun x => Prod.mk x a.2) row).trans (congrArg (Prod.mk b.1) col)

/-- Multiplication by a left and a right diagonal unit determines both indices.
Even a map that is not injective has a unique common index map on nonzero products. -/
theorem apply_eq_reindex {f : Slot A → Slot B} (h : PreservesProducts f) (a : Slot A) :
    Eq (f a) (reindex (indexMap f) a) :=
  pair_eq (h a.1 a.1 a.2).right.left (h a.1 a.2 a.2).left

/-- Any index map producing the given slot map agrees pointwise with the recovered map. -/
theorem indexMap_unique {f : Slot A → Slot B} {g : A → B}
    (realizes : ∀ a, Eq (f a) (reindex g a)) (i : A) : Eq (indexMap f i) (g i) :=
  congrArg Prod.fst (realizes ⟨i,i⟩)

/-- A bijection on slots preserving products induces a bijection on indices. -/
theorem indexMap_bijective {f : Slot A → Slot B}
    (bij : Function.Bijective f) (h : PreservesProducts f) :
    Function.Bijective (indexMap f) :=
  And.intro
    (fun {i j} eq => congrArg Prod.fst (bij.left
      (((apply_eq_reindex h ⟨i,i⟩).trans (congrArg (fun x => Prod.mk x x) eq)).trans
        (apply_eq_reindex h ⟨j,j⟩).symm)))
    (fun b => (bij.right ⟨b,b⟩).elim fun a eq =>
      Exists.intro a.1 (congrArg Prod.fst ((apply_eq_reindex h a).symm.trans eq)))

/-- Reindexing by an injection preserves and reflects the whole nonzero product
relation. In particular, pairs with product zero cannot acquire a nonzero product. -/
theorem reindex_product_iff {g : A → B} (inj : Function.Injective g) (a b c : Slot A) :
    Iff (ProductIs (reindex g a) (reindex g b) (reindex g c)) (ProductIs a b c) :=
  Iff.intro (fun h => ⟨inj h.left, inj h.right.left, inj h.right.right⟩)
    (fun h => ⟨congrArg g h.left, congrArg g h.right.left, congrArg g h.right.right⟩)

/-- A permutation of matrix units preserves products precisely when one index
bijection acts on both endpoints. The witness in the forward direction is explicit. -/
theorem bijection_preserves_iff {f : Slot A → Slot B} (bij : Function.Bijective f) :
    Iff (PreservesProducts f)
      (Exists fun g : A → B => And (Function.Bijective g) (∀ a, Eq (f a) (reindex g a))) :=
  Iff.intro (fun h => Exists.intro (indexMap f) ⟨indexMap_bijective bij h, apply_eq_reindex h⟩)
    (fun witness => witness.elim fun _g data i j k =>
      let first := data.right ⟨i,j⟩
      let second := data.right ⟨j,k⟩
      let result := data.right ⟨i,k⟩
      And.intro ((congrArg Prod.snd first).trans (congrArg Prod.fst second).symm)
        ⟨(congrArg Prod.fst result).trans (congrArg Prod.fst first).symm,
         (congrArg Prod.snd result).trans (congrArg Prod.snd second).symm⟩)

end Omega.MatrixUnit
