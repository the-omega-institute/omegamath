/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Topology.Surface.Potential
public import OmegaMath.Topology.Surface.SecondCohomology

/-!
Omega original.

First cohomology of a signed cell surface with removed faces, for every commutative coefficient
group, described by explicit isomorphisms. The edge functions with vanishing curl off the removed
faces are first cohomology together with one copy of the coefficients for every vertex, minus one
for every linked class of vertices; and they are the kernel of a map whose cokernel is second
cohomology. No number of elements enters.
-/

noncomputable section

@[expose] public section

namespace Omega.Multigraph

variable {E : Type u} {F : Type v} (M : Multigraph E F) (sign : E → Bool)
variable {V : Type x} (N : Multigraph E V)
variable {A : Type w} {relation : A → A → Prop} (G : GroupOps A relation)

/-- The signed curl vanishes at every face outside `S`. -/
def SignedClosedOff (S : F → Prop) (c : E → A) : Prop :=
  ∀ f, Not (S f) → G.eqv (M.signedCurl G sign c f) G.zero

variable {G} (law : G.CommLaws)
include law

/-- The edge functions whose signed curl vanishes off `S` form a subgroup. -/
theorem signedClosedOff_isSubgroup (S : F → Prop) :
    (G.pointwise E).IsSubgroup (M.SignedClosedOff sign G S) :=
  (law.pointwise E).preimage (law.pointwise F) (M.signedCurl_isHom law sign)
    (law.vanishing_isSubgroup (fun f => Not (S f)))

/-- The group of the edge functions whose signed curl vanishes off `S`. -/
def signedClosedOffGroup (S : F → Prop) :
    GroupOps (Subtype (M.SignedClosedOff sign G S))
      (fun c d => ∀ e, relation (c.val e) (d.val e)) :=
  (G.pointwise E).subgroup _ (M.signedClosedOff_isSubgroup sign law S)

/-- First cohomology with the faces in `S` removed: the edge functions whose signed curl vanishes
off `S`, modulo gradients. -/
def firstCohomology (S : F → Prop) :
    GroupOps (Subtype (M.SignedClosedOff sign G S))
      (fun c d => N.IsGradient G ((G.pointwise E).sub c.val d.val)) :=
  (M.signedClosedOffGroup sign law S).quotient (fun c => N.IsGradient G c.val)

/-- The edge functions whose signed curl vanishes off `S` satisfy the laws of a commutative
group. -/
theorem signedClosedOffGroup_laws (S : F → Prop) : (M.signedClosedOffGroup sign law S).CommLaws :=
  (law.pointwise E).subgroup _ (M.signedClosedOff_isSubgroup sign law S)

/-- First cohomology satisfies the laws of a commutative group. -/
theorem firstCohomology_laws (S : F → Prop) : (M.firstCohomology sign N law S).CommLaws :=
  (M.signedClosedOffGroup_laws sign law S).quotient _
    ((law.pointwise E).comap_subgroup (M.signedClosedOff_isSubgroup sign law S)
      (N.isGradient_isSubgroup law))

/-- If all gradients are closed off `S`, an edge function closed off `S` is the same as its class in
first cohomology together with a gradient: it is the reduced edge function plus the gradient of its
potential. This is an explicit isomorphism for every commutative coefficient group. -/
theorem closed_off_split (S : F → Prop)
    (closed : ∀ g : V → A, M.SignedClosedOff sign G S (N.gradient G g)) :
    (M.signedClosedOffGroup sign law S).IsIso
      ((M.firstCohomology sign N law S).prod (N.gradientGroup law)) (N.splitOff law)
      (N.joinGradient law (M.signedClosedOff_isSubgroup sign law S) closed) :=
  N.subgroup_gradient_split law (M.signedClosedOff_isSubgroup sign law S) closed

/-- First cohomology with the faces in `S` removed, for every commutative coefficient group whose
gradients are closed off `S`: a class together with a vertex function is the same as an edge
function closed off `S` together with one value on each linked class of vertices. This explicit
isomorphism replaces the count of first cohomology and needs no finite coefficient group. -/
theorem first_cohomology_split (S : F → Prop)
    (closed : ∀ g : V → A, M.SignedClosedOff sign G S (N.gradient G g)) :
    ((M.firstCohomology sign N law S).prod (G.pointwise V)).IsIso
      ((M.signedClosedOffGroup sign law S).prod
        (G.functionsOn (fun v => Eq (N.representative v) v)))
      (fun a => ⟨⟨(G.pointwise E).add (N.reduced G a.fst.val) (N.gradient G a.snd),
          (M.signedClosedOff_isSubgroup sign law S).right.right.left _ _
            ((M.signedClosedOff_isSubgroup sign law S).right.right.left _ _ a.fst.property
              ((M.signedClosedOff_isSubgroup sign law S).right.right.right _
                (closed (N.potential G a.fst.val)))) (closed a.snd)⟩, a.snd⟩)
      (fun b => ⟨b.fst, fun v => G.add (N.potential G b.fst.val v)
        (b.snd (N.representative v))⟩) :=
  N.quotient_gradient_split law (M.signedClosedOff_isSubgroup sign law S) closed

/-- The signed curl off `S` gives an exact sequence for every commutative coefficient group. Two
edge functions have the same curl off `S` exactly when they differ by one that is closed off `S`;
and prescribed values off `S` are a curl exactly when they have the same sums over the classes as
zero, which second cohomology records. The second part assumes that every class contains a face of
`S` or avoids `S`. -/
theorem curl_off_exact (faces : Enumeration F) (S : F → Prop) (cases : M.MeetsOrAvoids S)
    {ε : F → F → Bool}
    (orients : ∀ q, M.OrientableClass sign S q → M.Orients sign q (ε q)) :
    And (∀ c d : E → A, Iff
        (∀ f, Not (S f) → G.eqv (M.signedCurl G sign c f) (M.signedCurl G sign d f))
        (M.SignedClosedOff sign G S ((G.pointwise E).sub c d)))
      (∀ v : F → A, Iff (M.IsCurlOff sign G S v)
        ((M.classValues sign G S).eqv (M.totals G faces ε v) (M.classValues sign G S).zero)) :=
  have difference (c d : E → A) (f : F) := (M.signedCurl_isHom law sign).map_sub
    (law.pointwise E) (law.pointwise F) c d f
  And.intro
    (fun c d => Iff.intro
      (fun h f out => law.trans (difference c d f) ((law.sub_eq_zero_iff _ _).mpr (h f out)))
      (fun h f out => (law.sub_eq_zero_iff _ _).mp
        (law.trans (law.symm (difference c d f)) (h f out))))
    (M.isCurlOff_iff_totals sign law faces S cases orients)

end Omega.Multigraph
