/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Heap.Basic
public import OmegaMath.Topology.SimplicialCoboundary

/-!
Omega original.

Ordered coarse-graining of boundary products in a group that need not be commutative. Replacing
a contiguous part of a boundary path multiplies its holonomy on the right by the holonomy of the
glued cell, carried back to the root along the unchanged first part of the path.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace GroupOps

variable {A : Type u} {relation : A → A → Prop} (G : GroupOps A relation)

/-- The holonomy `P⁻¹ B⁻¹ C P` of a cell glued along the path with holonomy `B`, replaced by the
path with holonomy `C`, and carried back to the root along the path with holonomy `P`. -/
def anchoredCell (P B C : A) : A := G.mul (G.mul (G.mul (G.inv P) (G.inv B)) C) P

namespace Laws

variable {G} (law : G.Laws)
include law

/-- Replacing the middle factor `B` of a boundary product by `C` multiplies the product on the
right by the anchored cell: `D C P = (D B P) (P⁻¹ B⁻¹ C P)`. -/
theorem coarse_grain (P B C D : A) :
    G.eqv (G.mul (G.mul D C) P) (G.mul (G.mul (G.mul D B) P) (G.anchoredCell P B C)) :=
  have cancel : G.eqv (G.mul (G.mul B P) (G.anchoredCell P B C)) (G.mul C P) :=
    law.trans (law.mul_congr_right (G.mul B P)
        (law.trans (law.mul_congr_left (law.mul_congr_left (law.symm (law.mul_inv_rev B P)) C) P)
          (law.mul_assoc (G.inv (G.mul B P)) C P)))
      (law.mul_inv_cancel_left (G.mul B P) (G.mul C P))
  law.symm (law.trans (law.mul_congr_left (law.mul_assoc D B P) (G.anchoredCell P B C))
    (law.trans (law.mul_assoc D (G.mul B P) (G.anchoredCell P B C))
      (law.trans (law.mul_congr_right D cancel) (law.symm (law.mul_assoc D C P)))))

/-- If each of the first `n` steps turns a boundary product `D B P` into `D C P`, then the last
boundary product is the first one times the ordered product of the `n` anchored cells. -/
theorem coarse_grain_steps (P B C D boundary : Nat → A) (n : Nat)
    (glue : ∀ k, k.lt n →
      And (G.eqv (boundary k) (G.mul (G.mul (D k) (B k)) (P k)))
        (G.eqv (boundary k.succ) (G.mul (G.mul (D k) (C k)) (P k)))) :
    G.eqv (boundary n) (G.mul (boundary Nat.zero)
      (G.orderedProduct (fun k => G.anchoredCell (P k) (B k) (C k)) n)) :=
  let cell := fun k => G.anchoredCell (P k) (B k) (C k)
  Nat.rec (motive := fun n => (∀ k, k.lt n →
      And (G.eqv (boundary k) (G.mul (G.mul (D k) (B k)) (P k)))
        (G.eqv (boundary k.succ) (G.mul (G.mul (D k) (C k)) (P k)))) →
      G.eqv (boundary n) (G.mul (boundary Nat.zero) (G.orderedProduct cell n)))
    (fun _ => law.symm (law.mul_one (boundary Nat.zero)))
    (fun k ih glue =>
      have step := glue k (Nat.lt_succ_self k)
      have before := ih (fun i h => glue i (Nat.lt_succ_of_lt h))
      law.trans step.right (law.trans (law.coarse_grain (P k) (B k) (C k) (D k))
        (law.trans (law.mul_congr_left (law.trans (law.symm step.left) before) (cell k))
          (law.mul_assoc (boundary Nat.zero) (G.orderedProduct cell k) (cell k)))))
    n glue

end Laws
end GroupOps

namespace SimplicialCoboundary.VertexChain

variable {V : Sort v}

/-- The path that follows the first path and then the second. -/
def append {first middle last : V} (p : VertexChain V first middle)
    (q : VertexChain V middle last) : VertexChain V first last :=
  VertexChain.rec (motive := fun x y _ => VertexChain V y last → VertexChain V x last)
    (fun _ q => q) (fun x _ _ _ joined q => cons (x True.intro) (joined q)) p q

/-- The path traversed backwards. -/
def reverse {first last : V} (p : VertexChain V first last) : VertexChain V last first :=
  VertexChain.rec (motive := fun x y _ => VertexChain V y x) (fun x => nil (x True.intro))
    (fun x y _ _ back => append back (cons (y True.intro) (nil (x True.intro)))) p

variable {A : Type u} {relation : A → A → Prop} (G : GroupOps A relation) (U : V → V → A)

/-- The holonomy `U(v(m-1), v(m)) ⋯ U(v(0), v(1))` of a path, later edges on the left. -/
def holonomy {first last : V} (p : VertexChain V first last) : A :=
  VertexChain.rec (motive := fun _ _ _ => A) (fun _ => G.one)
    (fun x y _ _ tail => G.mul tail (U (x True.intro) (y True.intro))) p

variable {G} (law : G.Laws)
include law

/-- The holonomy of a joined path is the product of the two holonomies, the later path on the
left. -/
theorem holonomy_append {first middle last : V} (p : VertexChain V first middle)
    (q : VertexChain V middle last) :
    G.eqv ((p.append q).holonomy G U) (G.mul (q.holonomy G U) (p.holonomy G U)) :=
  VertexChain.rec (motive := fun _ y p => ∀ q : VertexChain V y last,
      G.eqv ((p.append q).holonomy G U) (G.mul (q.holonomy G U) (p.holonomy G U)))
    (fun _ q => law.symm (law.mul_one (q.holonomy G U)))
    (fun x y _ tail ih q =>
      let edge := U (x True.intro) (y True.intro)
      law.trans (law.mul_congr_left (ih q) edge)
        (law.mul_assoc (q.holonomy G U) (tail.holonomy G U) edge)) p q

/-- If reversing an edge inverts its transport, then reversing a path inverts its holonomy. -/
theorem holonomy_reverse (inverse : ∀ x y, G.eqv (U y x) (G.inv (U x y))) {first last : V}
    (p : VertexChain V first last) :
    G.eqv (p.reverse.holonomy G U) (G.inv (p.holonomy G U)) :=
  VertexChain.rec (motive := fun _ _ p => G.eqv (p.reverse.holonomy G U) (G.inv (p.holonomy G U)))
    (fun _ => law.symm law.inv_one)
    (fun x y _ tail ih =>
      let edge := U (x True.intro) (y True.intro)
      law.trans (holonomy_append U law tail.reverse
          (cons (y True.intro) (nil (x True.intro))))
        (law.trans (law.mul_congr
            (law.trans (law.one_mul _) (inverse (x True.intro) (y True.intro))) ih)
          (law.symm (law.mul_inv_rev (tail.holonomy G U) edge)))) p

end SimplicialCoboundary.VertexChain

namespace SimplicialCoboundary

/-- A list of gluing steps that turns one path with fixed ends into another. Each step writes the
current path as `before`, `shared`, `after` and replaces `shared` by a path `replacement` with
the same two ends. A boundary loop at a root is the case of equal ends, and every step keeps
that root. -/
inductive Gluings (V : Sort v) (first last : V) :
    VertexChain V first last → VertexChain V first last → Type v where
  | done (path : VertexChain V first last) : Gluings V first last path path
  | glue {a b : V} (before : VertexChain V first a) (shared replacement : VertexChain V a b)
      (after : VertexChain V b last) {target : VertexChain V first last}
      (rest : Gluings V first last (before.append (replacement.append after)) target) :
      Gluings V first last (before.append (shared.append after)) target

namespace Gluings

variable {V : Sort v} {first last : V} {A : Type u} {relation : A → A → Prop}
variable (G : GroupOps A relation) (U : V → V → A)

/-- The product of the anchored cell holonomies in the order of the gluing steps. -/
def cells {source target : VertexChain V first last} (steps : Gluings V first last source target) :
    A :=
  Gluings.rec (motive := fun _ _ _ => A) (fun _ => G.one)
    (fun before shared replacement _ _ _ product =>
      G.mul (G.anchoredCell (before.holonomy G U) (shared.holonomy G U)
        (replacement.holonomy G U)) product) steps

variable {G} (law : G.Laws)
include law

private theorem holonomy_three {a b : V} (before : VertexChain V first a)
    (middle : VertexChain V a b) (after : VertexChain V b last) :
    G.eqv ((before.append (middle.append after)).holonomy G U)
      (G.mul (G.mul (after.holonomy G U) (middle.holonomy G U)) (before.holonomy G U)) :=
  law.trans (VertexChain.holonomy_append U law before (middle.append after))
    (law.mul_congr_left (VertexChain.holonomy_append U law middle after) (before.holonomy G U))

/-- The holonomy of the outer boundary is the holonomy of the first boundary times the ordered
product of the anchored cell holonomies, one for each gluing step. -/
theorem holonomy_eq {source target : VertexChain V first last}
    (steps : Gluings V first last source target) :
    G.eqv (target.holonomy G U) (G.mul (source.holonomy G U) (steps.cells G U)) :=
  Gluings.rec (motive := fun source target steps =>
      G.eqv (target.holonomy G U) (G.mul (source.holonomy G U) (steps.cells G U)))
    (fun path => law.symm (law.mul_one (path.holonomy G U)))
    (fun before shared replacement after _ rest ih =>
      let P := before.holonomy G U
      let B := shared.holonomy G U
      let C := replacement.holonomy G U
      let D := after.holonomy G U
      let w := G.anchoredCell P B C
      have step := law.trans (holonomy_three U law before replacement after)
        (law.trans (law.coarse_grain P B C D)
          (law.mul_congr_left (law.symm (holonomy_three U law before shared after)) w))
      law.trans ih (law.trans (law.mul_congr_left step (rest.cells G U))
        (law.mul_assoc ((before.append (shared.append after)).holonomy G U) w
          (rest.cells G U)))) steps

/-- A loop built up from the constant path at its root has as holonomy the ordered product of the
anchored cell holonomies. -/
theorem holonomy_eq_cells {root : V} {target : VertexChain V root root}
    (steps : Gluings V root root (VertexChain.nil root) target) :
    G.eqv (target.holonomy G U) (steps.cells G U) :=
  law.trans (steps.holonomy_eq U law) (law.one_mul (steps.cells G U))

/-- The anchored cell holonomy is the holonomy of the closed path that runs from the root to the
cell, along the replacement, back along the shared path, and back to the root. -/
theorem anchoredCell_eq_holonomy (inverse : ∀ x y, G.eqv (U y x) (G.inv (U x y))) {a b : V}
    (before : VertexChain V first a) (shared replacement : VertexChain V a b) :
    G.eqv (G.anchoredCell (before.holonomy G U) (shared.holonomy G U)
        (replacement.holonomy G U))
      ((before.append (replacement.append (shared.reverse.append before.reverse))).holonomy
        G U) :=
  law.symm (law.trans (holonomy_three U law before replacement _)
    (law.mul_congr_left (law.mul_congr_left
      (law.trans (VertexChain.holonomy_append U law shared.reverse before.reverse)
        (law.mul_congr (VertexChain.holonomy_reverse U law inverse before)
          (VertexChain.holonomy_reverse U law inverse shared)))
      (replacement.holonomy G U)) (before.holonomy G U)))

end Gluings
end SimplicialCoboundary
end Omega
