/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.BigOperators.CommGroup
public import OmegaMath.Topology.Surface.Gradient

/-!
Omega original.

Potentials of edge functions on a finite directed multigraph, computed while the ends of the edges
are merged one after another. Subtracting the gradient of the potential chooses one edge function
from every coset of gradients, additively, and vertex functions split into gradients and one
constant on each linked class.
-/

noncomputable section

@[expose] public section

namespace Omega.Multigraph

variable {E : Type u} {V : Type v} (N : Multigraph E V)
variable {A : Type w} {relation : A → A → Prop} (G : GroupOps A relation)

/-- After merging the ends of the listed edges, the sum of an edge function along a chain from the
representative of a vertex to the vertex. -/
def potentialAfter (es : List E) (c : E → A) : V → A :=
  List.rec (motive := fun _ => V → A) (fun _ => G.zero)
    (fun e es p v => G.add (p v)
      (G.pick (N.test.same (N.representativeAfter es (N.source e)) (N.representativeAfter es v))
        (G.sub (G.sub (p (N.target e)) (p (N.source e))) (c e)))) es

/-- The potential of an edge function, normalised to zero at every representative. -/
def potential (c : E → A) (v : V) : A :=
  G.sub (N.potentialAfter G N.edges.list c v)
    (N.potentialAfter G N.edges.list c (N.representative v))

/-- The edge function minus the gradient of its potential. -/
def reduced (c : E → A) (e : E) : A := G.sub (c e) (N.gradient G (N.potential G c) e)

variable {G} (law : G.CommLaws)
include law

/-- The sum along the chosen chains is additive in the edge function. -/
theorem potentialAfter_isHom (es : List E) :
    (G.pointwise E).IsHom (G.pointwise V) (N.potentialAfter G es) :=
  List.rec (motive := fun es => (G.pointwise E).IsHom (G.pointwise V) (N.potentialAfter G es))
    (And.intro (fun _ _ _ _ => law.refl _) (fun _ _ _ => law.symm (law.zero_add G.zero)))
    (fun e _ ih => And.intro
      (fun _ _ h v => law.add_congr (ih.congr h v) (law.pick_congr _
        (law.sub_congr (law.sub_congr (ih.congr h (N.target e)) (ih.congr h (N.source e))) (h e))))
      (fun a b v => law.trans
        (law.add_congr (ih.map_add a b v) (law.trans
          (law.pick_congr _ (law.trans
            (law.sub_congr (law.trans
              (law.sub_congr (ih.map_add a b (N.target e)) (ih.map_add a b (N.source e)))
              (law.add_sub_add _ _ _ _)) (law.refl _)) (law.add_sub_add _ _ _ _)))
          (law.pick_add _ _ _)))
        (law.add_interchange _ _ _ _))) es

/-- The potential is additive in the edge function. -/
theorem potential_isHom : (G.pointwise E).IsHom (G.pointwise V) (N.potential G) :=
  have hom := N.potentialAfter_isHom law N.edges.list
  And.intro (fun _ _ h v => law.sub_congr (hom.congr h v) (hom.congr h (N.representative v)))
    (fun a b v => law.trans
      (law.sub_congr (hom.map_add a b v) (hom.map_add a b (N.representative v)))
      (law.add_sub_add _ _ _ _))

/-- The sum of a gradient along the chosen chain is the difference of the vertex function at its
two ends. -/
theorem potentialAfter_gradient (es : List E) (g : V → A) (v : V) :
    G.eqv (N.potentialAfter G es (N.gradient G g) v)
      (G.sub (g v) (g (N.representativeAfter es v))) :=
  List.rec (motive := fun es => ∀ v, G.eqv (N.potentialAfter G es (N.gradient G g) v)
      (G.sub (g v) (g (N.representativeAfter es v))))
    (fun v => law.symm (law.sub_self (g v)))
    (fun e es ih v =>
      let a := N.representativeAfter es (N.source e)
      let b := N.representativeAfter es (N.target e)
      let step : A := G.sub (G.sub (N.potentialAfter G es (N.gradient G g) (N.target e))
        (N.potentialAfter G es (N.gradient G g) (N.source e))) (N.gradient G g e)
      have exchange (t s x y : A) :
          G.eqv (G.sub (G.sub (G.sub t y) (G.sub s x)) (G.sub t s)) (G.sub x y) :=
        have split : G.eqv (G.sub (G.sub t y) (G.sub s x)) (G.add (G.sub t s) (G.sub x y)) :=
          law.trans (law.add_congr (law.refl _) (law.neg_sub s x))
            (law.trans (law.add_congr (law.refl _) (law.add_comm x (G.neg s)))
              (law.trans (law.add_interchange t (G.neg y) (G.neg s) x)
                (law.add_congr (law.refl _) (law.add_comm (G.neg y) x))))
        law.trans (law.sub_congr (law.trans split (law.add_comm _ _)) (law.refl _))
          (law.add_sub_cancel _ _)
      have value : G.eqv step (G.sub (g a) (g b)) :=
        law.trans (law.sub_congr (law.sub_congr (ih (N.target e)) (ih (N.source e))) (law.refl _))
          (exchange _ _ _ _)
      (N.redirect_cases a b (N.representativeAfter es v)).elim
        (fun h => law.trans
          (law.add_congr (ih v) (law.trans (law.of_eq (congrArg (fun t => G.pick t step)
            ((N.test.same_iff a (N.representativeAfter es v)).mpr h.left))) value))
          (law.trans
            (law.add_congr (law.of_eq (congrArg (fun r => G.sub (g v) (g r)) h.left.symm))
              (law.refl _))
            (law.trans (law.sub_add_sub (g v) (g a) (g b))
              (law.of_eq (congrArg (fun r => G.sub (g v) (g r)) h.right.symm)))))
        (fun h => law.trans
          (law.add_congr (ih v) (law.of_eq (congrArg (fun t => G.pick t step)
            (N.test.of_ne h.left))))
          (law.trans (law.add_zero _)
            (law.of_eq (congrArg (fun r => G.sub (g v) (g r)) h.right.symm))))) es v

/-- The potential vanishes at every representative. -/
theorem potential_representative (c : E → A) (v : V) :
    G.eqv (N.potential G c (N.representative v)) G.zero :=
  law.trans (law.of_eq (congrArg (fun r => G.sub (N.potentialAfter G N.edges.list c
    (N.representative v)) (N.potentialAfter G N.edges.list c r)) (N.representative_idem v)))
    (law.sub_self _)

/-- The potential of a gradient is the vertex function minus its value at the representative. -/
theorem potential_gradient (g : V → A) (v : V) :
    G.eqv (N.potential G (N.gradient G g) v) (G.sub (g v) (g (N.representative v))) :=
  law.trans (law.sub_congr (N.potentialAfter_gradient law N.edges.list g v)
      (law.trans (N.potentialAfter_gradient law N.edges.list g (N.representative v))
        (law.trans (law.of_eq (congrArg (fun r => G.sub (g (N.representative v)) (g r))
          (N.representative_idem v))) (law.sub_self _))))
    (law.sub_zero _)

/-- An edge function is a gradient exactly when it is the gradient of its computed potential. -/
theorem isGradient_iff_potential (c : E → A) :
    Iff (N.IsGradient G c) (∀ e, G.eqv (c e) (N.gradient G (N.potential G c) e)) :=
  Iff.intro
    (fun h => h.elim (fun g k e =>
      law.trans (k e) (law.symm (law.trans
        ((N.gradient_isHom law).congr (fun v => law.trans ((N.potential_isHom law).congr k v)
          (N.potential_gradient law g v)) e)
        (law.trans (law.trans (law.add_sub_add _ _ _ _) (law.add_congr (law.refl _)
          (law.trans (law.sub_congr (law.of_eq (congrArg (fun r => G.neg (g r))
            (N.representative_edge e).symm)) (law.refl _)) (law.sub_self _))))
          (law.add_zero _))))))
    (fun h => Exists.intro _ h)

/-- Subtracting the gradient of the potential is additive. -/
theorem reduced_isHom : (G.pointwise E).IsHom (G.pointwise E) (N.reduced G) :=
  have grad := (N.potential_isHom law).comp (law.pointwise E) (N.gradient_isHom law)
  And.intro (fun _ _ h e => law.sub_congr (h e) (grad.congr h e))
    (fun a b e => law.trans (law.sub_congr (law.refl _) (grad.map_add a b e))
      (law.add_sub_add _ _ _ _))

/-- Two edge functions that differ by a gradient have the same reduced edge function. -/
theorem reduced_congr {c d : E → A} (h : N.IsGradient G ((G.pointwise E).sub c d)) (e : E) :
    G.eqv (N.reduced G c e) (N.reduced G d e) :=
  (law.sub_eq_zero_iff _ _).mp (law.trans
    (law.symm ((N.reduced_isHom law).map_sub (law.pointwise E) (law.pointwise E) c d e))
    ((law.sub_eq_zero_iff _ _).mpr ((N.isGradient_iff_potential law _).mp h e)))

/-- Vertex functions split: a vertex function is determined by its gradient together with its
values at the representatives of the linked classes, and all such data occur. This is an explicit
isomorphism for every commutative coefficient group. -/
theorem vertex_functions_split :
    (G.pointwise V).IsIso
      (((G.pointwise E).subgroup (N.IsGradient G) (N.isGradient_isSubgroup law)).prod
        (G.functionsOn (fun v => Eq (N.representative v) v)))
      (fun g => ⟨⟨N.gradient G g, Exists.intro g (fun _ => law.refl _)⟩, g⟩)
      (fun a v => G.add (N.potential G a.fst.val v) (a.snd (N.representative v))) :=
  And.intro
    (And.intro
      (fun _ _ h => And.intro ((N.gradient_isHom law).congr h) (fun v _ => h v))
      (fun _ _ h v => law.add_congr ((N.potential_isHom law).congr h.left v)
        (h.right _ (N.representative_idem v))))
    (And.intro
      (fun a b => And.intro ((N.gradient_isHom law).map_add a b) (fun _ _ => law.refl _))
      (And.intro
        (fun g v => law.trans (law.add_congr (N.potential_gradient law g v) (law.refl _))
          (law.sub_add_cancel _ _))
        (fun a => And.intro
          (fun e => law.trans ((N.gradient_isHom law).map_add (N.potential G a.fst.val)
              (fun v => a.snd (N.representative v)) e)
            (law.trans (law.add_congr
                (law.symm ((N.isGradient_iff_potential law a.fst.val).mp a.fst.property e))
                ((law.sub_eq_zero_iff _ _).mpr (law.of_eq (congrArg a.snd
                  (N.representative_edge e).symm))))
              (law.add_zero _)))
          (fun v root => law.trans
            (law.add_congr
              (Eq.subst (motive := fun r => G.eqv (N.potential G a.fst.val r) G.zero) root
                (N.potential_representative law a.fst.val v))
              (law.of_eq (congrArg a.snd root)))
            (law.zero_add _)))))

/-- Let `Z` be a group of edge functions that contains all gradients. A class of `Z` modulo
gradients together with a vertex function is the same as an element of `Z` together with one value
on each linked class of vertices. This is an explicit isomorphism for every commutative
coefficient group. -/
theorem quotient_gradient_split {Z : (E → A) → Prop} (sub : (G.pointwise E).IsSubgroup Z)
    (gradients : ∀ g, Z (N.gradient G g)) :
    let H := (G.pointwise E).subgroup Z sub
    ((H.quotient (fun c => N.IsGradient G c.val)).prod (G.pointwise V)).IsIso
      (H.prod (G.functionsOn (fun v => Eq (N.representative v) v)))
      (fun a => ⟨⟨(G.pointwise E).add (N.reduced G a.fst.val) (N.gradient G a.snd),
          sub.right.right.left _ _ (sub.right.right.left _ _ a.fst.property
            (sub.right.right.right _ (gradients (N.potential G a.fst.val)))) (gradients a.snd)⟩,
        a.snd⟩)
      (fun b => ⟨b.fst, fun v => G.add (N.potential G b.fst.val v)
        (b.snd (N.representative v))⟩) :=
  have edges := law.pointwise E
  have grad := N.gradient_isHom law
  have pot := N.potential_isHom law
  have exact := N.isGradient_isSubgroup law
  And.intro
    (And.intro
      (fun _ _ h => And.intro
        (fun e => law.add_congr (N.reduced_congr law h.left e) (grad.congr h.right e))
        (fun v _ => h.right v))
      (fun _ _ h => And.intro
        (edges.quotient_of_eqv exact h.left)
        (fun v => law.add_congr (pot.congr h.left v) (h.right _ (N.representative_idem v)))))
    (And.intro
      (fun a b => And.intro
        (fun e => law.trans
          (law.add_congr ((N.reduced_isHom law).map_add a.fst.val b.fst.val e)
            (grad.map_add a.snd b.snd e)) (law.add_interchange _ _ _ _))
        (fun _ _ => law.refl _))
      (And.intro
        (fun a => And.intro
          (exact.left (N.gradient G ((G.pointwise V).sub a.snd (N.potential G a.fst.val))) _
            (fun e => law.trans (grad.map_sub (law.pointwise V) edges _ _ e)
              (law.symm (law.trans (law.sub_congr (law.trans (law.add_assoc _ _ _)
                (law.add_comm _ _)) (law.refl _)) (law.trans (law.add_sub_cancel _ _)
                  (law.add_comm _ _)))))
            (Exists.intro _ (fun _ => law.refl _)))
          (fun v => law.trans
            (law.add_congr
              (law.trans (pot.map_add _ _ v) (law.add_congr
                (law.trans (pot.map_sub edges (law.pointwise V) _ _ v)
                  (law.trans (law.sub_congr (law.refl _)
                    (law.trans (N.potential_gradient law _ v)
                      (law.trans (law.sub_congr (law.refl _)
                        (N.potential_representative law a.fst.val v)) (law.sub_zero _))))
                    (law.sub_self _)))
                (N.potential_gradient law a.snd v))) (law.refl _))
            (law.trans (law.add_congr (law.zero_add _) (law.refl _)) (law.sub_add_cancel _ _))))
        (fun b => And.intro
          (fun e => law.trans
            (law.add_congr (law.refl _)
              (law.trans (grad.map_add (N.potential G b.fst.val)
                  (fun v => b.snd (N.representative v)) e)
                (law.trans (law.add_congr (law.refl _) ((law.sub_eq_zero_iff _ _).mpr
                  (law.of_eq (congrArg b.snd (N.representative_edge e).symm)))) (law.add_zero _))))
            (law.sub_add_cancel _ _))
          (fun v root => law.trans
            (law.add_congr
              (Eq.subst (motive := fun r => G.eqv (N.potential G b.fst.val r) G.zero) root
                (N.potential_representative law b.fst.val v))
              (law.of_eq (congrArg b.snd root)))
            (law.zero_add _)))))

end Omega.Multigraph
