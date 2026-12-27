/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Group.Constructions
public import OmegaMath.Combinatorics.Multigraph

/-!
Omega original.

Gradients of vertex functions on a finite directed multigraph.
-/

noncomputable section

@[expose] public section

namespace Omega.Multigraph

variable {E : Type u} {V : Type v} (N : Multigraph E V)
variable {A : Type w} {relation : A → A → Prop} (G : GroupOps A relation)

/-- The gradient of a vertex function: the value at the head of an edge minus the value at its
tail. -/
def gradient (g : V → A) (e : E) : A := G.sub (g (N.target e)) (g (N.source e))

/-- The edge function is the gradient of some vertex function. -/
def IsGradient (c : E → A) : Prop :=
  Exists (fun g : V → A => ∀ e, G.eqv (c e) (N.gradient G g e))

variable {G} (law : G.CommLaws)
include law

/-- The gradient is a homomorphism. -/
theorem gradient_isHom : (G.pointwise V).IsHom (G.pointwise E) (N.gradient G) :=
  And.intro (fun _ _ h _ => law.sub_congr (h _) (h _)) (fun _ _ _ => law.add_sub_add _ _ _ _)

/-- The gradients form a subgroup. -/
theorem isGradient_isSubgroup : (G.pointwise E).IsSubgroup (N.IsGradient G) :=
  have range := (law.pointwise V).range_isSubgroup (law.pointwise E) (N.gradient_isHom law)
  have flip {c : E → A} (h : N.IsGradient G c) :
      Exists (fun g => (G.pointwise E).eqv (N.gradient G g) c) :=
    h.elim (fun g e => Exists.intro g (fun d => law.symm (e d)))
  have back {c : E → A} (h : Exists (fun g => (G.pointwise E).eqv (N.gradient G g) c)) :
      N.IsGradient G c := h.elim (fun g e => Exists.intro g (fun d => law.symm (e d)))
  And.intro (fun a b r h => back (range.left a b r (flip h)))
    (And.intro (back range.right.left)
      (And.intro (fun a b h g => back (range.right.right.left a b (flip h) (flip g)))
        (fun a h => back (range.right.right.right a (flip h)))))

/-- A vertex function has zero gradient exactly when it takes related values at linked
vertices. -/
theorem gradient_eq_zero_iff (g : V → A) :
    Iff (∀ e, G.eqv (N.gradient G g e) G.zero) (∀ x y, N.Linked x y → G.eqv (g x) (g y)) :=
  Iff.intro
    (fun h _ _ link => Linked.rec (motive := fun x y _ => G.eqv (g x) (g y))
      (fun e => law.symm ((law.sub_eq_zero_iff _ _).mp (h e))) (fun x => law.refl (g x))
      (fun _ => law.symm) (fun _ _ => law.trans) link)
    (fun h e => (law.sub_eq_zero_iff _ _).mpr (law.symm (h _ _ (.edge e))))

end Omega.Multigraph
