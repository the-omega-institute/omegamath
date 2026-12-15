/-
Copyright (c) 2026 The Omega Institute and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import Init
public import OmegaMath.Combinatorics.StarForming
import OmegaBuild.Commands

compile_only_with_mathlib

/-! Omega original.

Local obstructions in star-forming sets. Adapted from RegularBound,
PrivateClauses, BoundaryLoss, BareHeawoodPorts and PortReturn in
the-omega-institute/subquorum-colorings at
48728b42d39ab3de5de251c61da5a404ec418a69 (Apache-2.0).
The graph predicates are unrestricted. Callers provide propositional decisions
and, for the return results, the deletion witnesses.
-/

@[expose] public section

namespace Omega.StarForming

def TwoAt {Vertex : Type} (adjacency : Vertex → Vertex → Prop)
    (selection : Vertex → Prop) (outside : Vertex) : Prop :=
  (∃ first second, selection first ∧ selection second ∧ first ≠ second ∧
    adjacency outside first ∧ adjacency outside second) ∨
  (∃ center leaf, selection center ∧ selection leaf ∧
    adjacency outside center ∧ adjacency center leaf)

def Forms {Vertex : Type} (adjacency : Vertex → Vertex → Prop)
    (selection : Vertex → Prop) : Prop :=
  ∀ outside, ¬ selection outside → TwoAt adjacency selection outside

def Minimal {Vertex : Type} (adjacency : Vertex → Vertex → Prop)
    (selection : Vertex → Prop) : Prop :=
  Forms adjacency selection ∧ ∀ smaller : Vertex → Prop,
    (∀ vertex, smaller vertex → selection vertex) →
    (∃ vertex, selection vertex ∧ ¬ smaller vertex) → ¬ Forms adjacency smaller

def High {Vertex : Type} (adjacency : Vertex → Vertex → Prop)
    (selection : Vertex → Prop) (vertex : Vertex) : Prop :=
  selection vertex ∧ ∃ first second, selection first ∧ selection second ∧
    first ≠ second ∧ adjacency vertex first ∧ adjacency vertex second

def Failure {Vertex : Type} (adjacency : Vertex → Vertex → Prop)
    (selection : Vertex → Prop) (deleted outside : Vertex) : Prop :=
  ¬ selection outside ∧
    ¬ TwoAt adjacency (fun vertex => selection vertex ∧ vertex ≠ deleted) outside

def PortWitness {Vertex : Type} (inside : Vertex → Vertex → Prop)
    (core port selection : Vertex → Prop) (candidate : Vertex) : Prop :=
  ∃ boundary, core boundary ∧ port boundary ∧ selection boundary ∧
    inside boundary candidate ∧
    ∀ vertex, core vertex → selection vertex → inside boundary vertex → vertex = candidate

def ExportWitness {Vertex : Type} (inside ambient : Vertex → Vertex → Prop)
    (core port selection : Vertex → Prop) (candidate boundary outside : Vertex) : Prop :=
  core boundary ∧ port boundary ∧ selection boundary ∧
    inside boundary candidate ∧ ambient outside boundary ∧ ¬ inside outside boundary ∧
    (∀ vertex, core vertex → selection vertex → inside boundary vertex → vertex = candidate) ∧
    ¬ selection outside ∧
    (∀ vertex, ambient outside vertex → selection vertex → vertex = boundary)

def OnlyNeighbor {Vertex : Type} (adjacency : Vertex → Vertex → Prop)
    (selection : Vertex → Prop) (vertex neighbor : Vertex) : Prop :=
  adjacency vertex neighbor ∧ selection neighbor ∧
    ∀ other, selection other → adjacency vertex other → other = neighbor

def FailureShape {Vertex : Type} (adjacency : Vertex → Vertex → Prop)
    (selection : Vertex → Prop) (deleted outside : Vertex) : Prop :=
  OnlyNeighbor adjacency selection outside deleted ∨
  (adjacency outside deleted ∧ ∃ other, selection other ∧ other ≠ deleted ∧
    adjacency outside other ∧
    (∀ neighbor, selection neighbor → adjacency outside neighbor →
      neighbor = deleted ∨ neighbor = other) ∧
    (∀ leaf, selection leaf → adjacency other leaf → leaf = deleted)) ∨
  (¬ adjacency outside deleted ∧ ∃ support,
    OnlyNeighbor adjacency selection outside support ∧
    OnlyNeighbor adjacency selection support deleted)

section
variable [decideProp : ∀ p : Prop, Decidable p]
include decideProp

theorem forms_iff_hits {Vertex : Type} (adjacency : Vertex → Vertex → Prop)
    (selection : Vertex → Prop) : Forms adjacency selection ↔ Hits adjacency selection := by
  constructor
  · intro hforms clause hvalid
    cases clause with
    | closed center =>
      by_cases hselected : selection center
      · exact ⟨center, hselected, Or.inl rfl⟩
      · rcases hforms center hselected with ⟨first, second, hf, _, _, hedge, _⟩ |
            ⟨first, second, hf, _, hedge, _⟩ <;>
          exact ⟨first, hf, Or.inr hedge⟩
    | oriented center neighbor =>
      by_cases hselected : selection center
      · exact ⟨center, hselected, Or.inl rfl⟩
      · rcases hforms center hselected with ⟨first, second, hf, hs, hne, ha, hb⟩ |
            ⟨first, second, hf, hs, ha, hb⟩
        · by_cases hequal : first = neighbor
          · have hsecond : second ≠ neighbor := fun hsame => hne (hequal.trans hsame.symm)
            exact ⟨second, hs, Or.inr (Or.inl ⟨hb, hsecond⟩)⟩
          · exact ⟨first, hf, Or.inr (Or.inl ⟨ha, hequal⟩)⟩
        · by_cases hequal : first = neighbor
          · have hsecond : second ≠ center := by
              intro hsame
              exact hselected (hsame ▸ hs)
            subst first
            exact ⟨second, hs, Or.inr (Or.inr ⟨hb, hsecond⟩)⟩
          · exact ⟨first, hf, Or.inr (Or.inl ⟨ha, hequal⟩)⟩
  · intro hhits center houtside
    obtain ⟨neighbor, hneighbor, hclosed⟩ := hhits (.closed center) trivial
    have hedge : adjacency center neighbor := by
      rcases hclosed with hequal | hadjacent
      · exact False.elim (houtside (hequal ▸ hneighbor))
      · exact hadjacent
    obtain ⟨vertex, hvertex, horiented⟩ := hhits (.oriented center neighbor) hedge
    rcases horiented with hequal | ⟨hadjacent, hdifferent⟩ | ⟨hadjacent, _⟩
    · exact False.elim (houtside (hequal ▸ hvertex))
    · exact Or.inl ⟨vertex, neighbor, hvertex, hneighbor, hdifferent, hadjacent, hedge⟩
    · exact Or.inr ⟨neighbor, vertex, hneighbor, hvertex, hedge, hadjacent⟩

theorem minimal_iff_private {Vertex : Type} (adjacency : Vertex → Vertex → Prop)
    (selection : Vertex → Prop) :
    Minimal adjacency selection ↔ Hits adjacency selection ∧
      ∀ owner, selection owner → ∃ clause, Private adjacency selection clause owner := by
  constructor
  · intro hminimal
    have hhits := (forms_iff_hits adjacency selection).mp hminimal.1
    refine ⟨hhits, ?_⟩
    intro owner howner
    apply Decidable.byContradiction
    intro hnone
    have hdeleted : Hits adjacency (fun vertex => selection vertex ∧ vertex ≠ owner) := by
      intro clause hvalid
      by_cases hother : ∃ vertex, selection vertex ∧ Support adjacency clause vertex ∧
          vertex ≠ owner
      · obtain ⟨vertex, hvertex, hsupport, hdifferent⟩ := hother
        exact ⟨vertex, ⟨hvertex, hdifferent⟩, hsupport⟩
      · obtain ⟨vertex, hvertex, hsupport⟩ := hhits clause hvalid
        have hequal : vertex = owner := by
          apply Decidable.byContradiction
          intro hdifferent
          exact hother ⟨vertex, hvertex, hsupport, hdifferent⟩
        have hsupportOwner : Support adjacency clause owner := hequal ▸ hsupport
        have hprivate : Private adjacency selection clause owner := by
          refine ⟨hvalid, hsupportOwner, ?_⟩
          intro other hselected hsupportOther
          apply Decidable.byContradiction
          intro hdifferent
          exact hother ⟨other, hselected, hsupportOther, hdifferent⟩
        exact False.elim (hnone ⟨clause, hprivate⟩)
    exact hminimal.2 _ (fun _ hvertex => hvertex.1)
      ⟨owner, howner, fun hvertex => hvertex.2 rfl⟩
      ((forms_iff_hits adjacency _).mpr hdeleted)
  · rintro ⟨hhits, hprivate⟩
    refine ⟨(forms_iff_hits adjacency selection).mpr hhits, ?_⟩
    intro smaller hsubset hproper hforms
    obtain ⟨owner, howner, hmissing⟩ := hproper
    obtain ⟨clause, hvalid, _, hunique⟩ := hprivate owner howner
    obtain ⟨vertex, hvertex, hsupport⟩ :=
      (forms_iff_hits adjacency smaller).mp hforms clause hvalid
    have hequal := hunique vertex (hsubset vertex hvertex) hsupport
    exact hmissing (hequal ▸ hvertex)

theorem unsupported_has_export {Vertex : Type}
    (inside ambient : Vertex → Vertex → Prop) (core port selection : Vertex → Prop)
    (hinclusion : ∀ first second, inside first second → ambient first second)
    (hinside : ∀ first second, inside first second → core first ∧ core second)
    (hsymmInside : ∀ first second, inside first second → inside second first)
    (hsymmAmbient : ∀ first second, ambient first second → ambient second first)
    (hunchanged : ∀ vertex, core vertex → ¬ port vertex →
      ∀ neighbor, ambient vertex neighbor → inside vertex neighbor)
    (hminimal : Minimal ambient selection) (candidate : Vertex)
    (hcore : core candidate) (hnonport : ¬ port candidate) (hselected : selection candidate)
    (hunsupported : ¬ ∃ clause,
      Private inside (fun vertex => core vertex ∧ selection vertex) clause candidate) :
    ∃ boundary outside, ExportWitness inside ambient core port selection candidate boundary outside := by
  obtain ⟨globalClause, hvalid, hsupport, hunique⟩ :=
    ((minimal_iff_private ambient selection).mp hminimal).2 candidate hselected
  have hlocalEdge : ∀ neighbor, ambient neighbor candidate → inside neighbor candidate := by
    intro neighbor hedge
    exact hsymmInside _ _ (hunchanged candidate hcore hnonport neighbor
      (hsymmAmbient _ _ hedge))
  have hprivate : ∀ localClause, Valid inside localClause →
      Support inside localClause candidate →
      (∀ vertex, core vertex ∧ selection vertex → Support inside localClause vertex →
        Support ambient globalClause vertex) → False := by
    intro localClause hvalidLocal hsupportLocal htransfer
    apply hunsupported
    refine ⟨localClause, hvalidLocal, hsupportLocal, ?_⟩
    intro vertex hchosen hlocalSupport
    exact hunique vertex hchosen.2 (htransfer vertex hchosen hlocalSupport)
  cases globalClause with
  | closed center =>
    apply False.elim
    apply hprivate (.closed center) trivial
    · rcases hsupport with hequal | hedge
      · exact Or.inl hequal
      · exact Or.inr (hlocalEdge center hedge)
    · exact fun vertex _ hlocalSupport =>
        support_mono inside ambient hinclusion _ vertex hlocalSupport
  | oriented center neighbor =>
    rcases hsupport with hequal | ⟨hedge, hdifferent⟩ | ⟨hedge, hdifferent⟩
    · apply False.elim
      have holdEdge : inside center neighbor := by
        rw [← hequal]
        exact hunchanged candidate hcore hnonport neighbor (hequal ▸ hvalid)
      exact hprivate (.oriented center neighbor) holdEdge (Or.inl hequal)
        (fun vertex _ hlocalSupport => support_mono inside ambient hinclusion _ vertex hlocalSupport)
    · apply False.elim
      have hcandidateEdge := hlocalEdge center hedge
      by_cases holdEdge : inside center neighbor
      · exact hprivate (.oriented center neighbor) holdEdge
          (Or.inr (Or.inl ⟨hcandidateEdge, hdifferent⟩))
          (fun vertex _ hlocalSupport => support_mono inside ambient hinclusion _ vertex hlocalSupport)
      · apply hprivate (.closed center) trivial (Or.inr hcandidateEdge)
        intro vertex _ hlocalSupport
        rcases hlocalSupport with hsame | hlocalAdjacent
        · exact Or.inl hsame
        · have hdistinct : vertex ≠ neighbor := fun hsame => holdEdge (hsame ▸ hlocalAdjacent)
          exact Or.inr (Or.inl ⟨hinclusion _ _ hlocalAdjacent, hdistinct⟩)
    · have hcandidateEdge := hlocalEdge neighbor hedge
      by_cases holdEdge : inside center neighbor
      · exact False.elim (hprivate (.oriented center neighbor) holdEdge
          (Or.inr (Or.inr ⟨hcandidateEdge, hdifferent⟩))
          (fun vertex _ hlocalSupport => support_mono inside ambient hinclusion _ vertex hlocalSupport))
      have hcoreNeighbor := (hinside _ _ hcandidateEdge).1
      have hport : port neighbor := by
        apply Decidable.byContradiction
        intro hnotPort
        exact holdEdge (hsymmInside _ _ (hunchanged neighbor hcoreNeighbor hnotPort center
          (hsymmAmbient _ _ hvalid)))
      have htransfer : ∀ vertex, inside neighbor vertex →
          Support ambient (.oriented center neighbor) vertex := by
        intro vertex hlocalAdjacent
        have hdistinct : vertex ≠ center := by
          intro hsame
          exact holdEdge (hsymmInside _ _ (hsame ▸ hlocalAdjacent))
        exact Or.inr (Or.inr ⟨hinclusion _ _ hlocalAdjacent, hdistinct⟩)
      have hselectedNeighbor : selection neighbor := by
        apply Decidable.byContradiction
        intro hnotSelected
        apply hprivate (.closed neighbor) trivial (Or.inr hcandidateEdge)
        intro vertex hchosen hlocalSupport
        rcases hlocalSupport with hsame | hlocalAdjacent
        · exact False.elim (hnotSelected (hsame ▸ hchosen.2))
        · exact htransfer vertex hlocalAdjacent
      have houtside : ¬ selection center := by
        intro hcenter
        exact hdifferent (hunique center hcenter (Or.inl rfl)).symm
      have hnotCandidate : ¬ ambient center candidate := by
        intro hcenterCandidate
        apply hprivate (.closed center) trivial (Or.inr (hlocalEdge center hcenterCandidate))
        intro vertex _ hlocalSupport
        rcases hlocalSupport with hsame | hlocalAdjacent
        · exact Or.inl hsame
        · have hdistinct : vertex ≠ neighbor := fun hsame => holdEdge (hsame ▸ hlocalAdjacent)
          exact Or.inr (Or.inl ⟨hinclusion _ _ hlocalAdjacent, hdistinct⟩)
      refine ⟨neighbor, center, hcoreNeighbor, hport, hselectedNeighbor,
        hcandidateEdge, hvalid, holdEdge, ?_, houtside, ?_⟩
      · intro vertex _ hchosen hlocalAdjacent
        exact hunique vertex hchosen (htransfer vertex hlocalAdjacent)
      · intro vertex hcenterVertex hchosen
        apply Decidable.byContradiction
        intro hdistinct
        have hequal := hunique vertex hchosen (Or.inr (Or.inl ⟨hcenterVertex, hdistinct⟩))
        exact hnotCandidate (hequal ▸ hcenterVertex)

theorem boundary_certificate {Vertex : Type}
    (inside ambient : Vertex → Vertex → Prop) (core port selection : Vertex → Prop)
    (hinclusion : ∀ first second, inside first second → ambient first second)
    (hinside : ∀ first second, inside first second → core first ∧ core second)
    (hsymmInside : ∀ first second, inside first second → inside second first)
    (hsymmAmbient : ∀ first second, ambient first second → ambient second first)
    (hunchanged : ∀ vertex, core vertex → ¬ port vertex →
      ∀ neighbor, ambient vertex neighbor → inside vertex neighbor)
    (hminimal : Minimal ambient selection) (candidate : Vertex)
    (hcore : core candidate) (hnonport : ¬ port candidate) (hselected : selection candidate) :
    (∃ clause, Private inside (fun vertex => core vertex ∧ selection vertex) clause candidate) ∨
      PortWitness inside core port selection candidate := by

  by_cases localOwner : ∃ clause,
      Private inside (fun vertex => core vertex ∧ selection vertex) clause candidate
  · exact Or.inl localOwner
  obtain ⟨boundary, _, hc, hp, hs, edge, _, _, unique, _⟩ :=
    unsupported_has_export inside ambient core port selection hinclusion hinside
      hsymmInside hsymmAmbient hunchanged hminimal candidate hcore hnonport hselected localOwner
  exact Or.inr ⟨boundary, hc, hp, hs, edge, unique⟩

theorem only_failure_forces_bare_boundary {Vertex : Type}
    (adjacency : Vertex → Vertex → Prop) (selection : Vertex → Prop)
    (deleted port support : Vertex)
    (failure : ∃ outside, Failure adjacency selection deleted outside)
    (hother : ∀ outside, ¬ selection outside → outside ≠ port →
      TwoAt adjacency (fun vertex => selection vertex ∧ vertex ≠ deleted) outside)
    (hsupport : selection support) (hkeep : support ≠ deleted)
    (hedge : adjacency port support) (hnotdeleted : ¬ adjacency port deleted) :
    ¬ selection port ∧
      ∀ neighbor, adjacency port neighbor → selection neighbor → neighbor = support := by
  obtain ⟨outside, houtside, hfailure⟩ := failure
  have hequal : outside = port := by
    apply Decidable.byContradiction
    intro hdifferent
    exact hfailure (hother outside houtside hdifferent)
  subst outside
  refine ⟨houtside, ?_⟩
  intro neighbor hadjacent hselected
  apply Decidable.byContradiction
  intro hdifferent
  have hneighbor : neighbor ≠ deleted := by
    intro hequal
    exact hnotdeleted (hequal ▸ hadjacent)
  apply hfailure
  exact Or.inl ⟨neighbor, support, ⟨hselected, hneighbor⟩,
    ⟨hsupport, hkeep⟩, hdifferent, hadjacent, hedge⟩

theorem failure_iff_shapes {Vertex : Type}
    (adjacency : Vertex → Vertex → Prop) (selection : Vertex → Prop)
    (hforms : Forms adjacency selection) (deleted outside : Vertex)
    (hselected : selection deleted) (houtside : ¬ selection outside) :
    Failure adjacency selection deleted outside ↔
      FailureShape adjacency selection deleted outside := by
  constructor
  · intro hfailure
    by_cases hedge : adjacency outside deleted
    · by_cases hother : ∃ other, selection other ∧ adjacency outside other ∧ other ≠ deleted
      · obtain ⟨other, hotherSelected, hotherEdge, hotherDifferent⟩ := hother
        refine Or.inr (Or.inl ⟨hedge, other, hotherSelected, hotherDifferent, hotherEdge, ?_, ?_⟩)
        · intro neighbor hneighbor hneighborEdge
          by_cases hequal : neighbor = deleted
          · exact Or.inl hequal
          · apply Or.inr
            apply Decidable.byContradiction
            intro hdifferent
            exact hfailure.2 (Or.inl ⟨neighbor, other, ⟨hneighbor, hequal⟩,
              ⟨hotherSelected, hotherDifferent⟩, hdifferent, hneighborEdge, hotherEdge⟩)
        · intro leaf hleaf hleafEdge
          apply Decidable.byContradiction
          intro hdifferent
          exact hfailure.2 (Or.inr ⟨other, leaf, ⟨hotherSelected, hotherDifferent⟩,
            ⟨hleaf, hdifferent⟩, hotherEdge, hleafEdge⟩)
      · refine Or.inl ⟨hedge, hselected, ?_⟩
        intro neighbor hneighbor hneighborEdge
        apply Decidable.byContradiction
        intro hdifferent
        exact hother ⟨neighbor, hneighbor, hneighborEdge, hdifferent⟩
    · apply Or.inr ∘ Or.inr
      refine ⟨hedge, ?_⟩
      rcases hforms outside houtside with ⟨first, second, hf, hs, hne, ha, hb⟩ |
        ⟨support, leaf, hs, hl, ha, hb⟩
      · have hfirst : first ≠ deleted := fun hequal => hedge (hequal ▸ ha)
        have hsecond : second ≠ deleted := fun hequal => hedge (hequal ▸ hb)
        exact False.elim (hfailure.2 (Or.inl ⟨first, second, ⟨hf, hfirst⟩,
          ⟨hs, hsecond⟩, hne, ha, hb⟩))
      · have hsupport : support ≠ deleted := fun hequal => hedge (hequal ▸ ha)
        have hleaf : leaf = deleted := by
          apply Decidable.byContradiction
          intro hdifferent
          exact hfailure.2 (Or.inr ⟨support, leaf, ⟨hs, hsupport⟩,
            ⟨hl, hdifferent⟩, ha, hb⟩)
        refine ⟨support, ⟨ha, hs, ?_⟩, ⟨hleaf ▸ hb, hselected, ?_⟩⟩
        · intro neighbor hneighbor hneighborEdge
          apply Decidable.byContradiction
          intro hne
          have kept : neighbor ≠ deleted := fun e => hedge (e ▸ hneighborEdge)
          exact hfailure.2 (Or.inl ⟨neighbor, support, ⟨hneighbor, kept⟩,
            ⟨hs, hsupport⟩, hne, hneighborEdge, ha⟩)
        · intro neighbor hneighbor hneighborEdge
          apply Decidable.byContradiction
          intro hdifferent
          exact hfailure.2 (Or.inr ⟨support, neighbor, ⟨hs, hsupport⟩,
            ⟨hneighbor, hdifferent⟩, ha, hneighborEdge⟩)
  · intro hshape
    refine ⟨houtside, ?_⟩
    intro hcovered
    rcases hshape with honly | ⟨_, other, hother, hotherDifferent, _, hneighbors, hleaves⟩ |
      ⟨_, support, houtsideOnly, hsupportOnly⟩
    · rcases hcovered with ⟨first, _, hf, _, _, ha, _⟩ |
        ⟨center, _, hc, _, ha, _⟩
      · exact hf.2 (honly.2.2 first hf.1 ha)
      · exact hc.2 (honly.2.2 center hc.1 ha)
    · rcases hcovered with ⟨first, second, hf, hs, hne, ha, hb⟩ |
        ⟨center, leaf, hc, hl, ha, hb⟩
      · have hfirst : first = other := (hneighbors first hf.1 ha).resolve_left hf.2
        have hsecond : second = other := (hneighbors second hs.1 hb).resolve_left hs.2
        exact hne (hfirst.trans hsecond.symm)
      · have hcenter : center = other := (hneighbors center hc.1 ha).resolve_left hc.2
        exact hl.2 (hleaves leaf hl.1 (hcenter ▸ hb))
    · rcases hcovered with ⟨first, second, hf, hs, hne, ha, hb⟩ |
        ⟨center, leaf, hc, hl, ha, hb⟩
      · have hfirst := houtsideOnly.2.2 first hf.1 ha
        have hsecond := houtsideOnly.2.2 second hs.1 hb
        exact hne (hfirst.trans hsecond.symm)
      · have hcenter := houtsideOnly.2.2 center hc.1 ha
        exact hl.2 (hsupportOnly.2.2 leaf hl.1 (hcenter ▸ hb))

theorem protected_port_returns {Vertex : Type}
    (adjacency : Vertex → Vertex → Prop) (selection block core : Vertex → Prop)
    (hsymmetric : ∀ first second, adjacency first second → adjacency second first)
    (hforms : Forms adjacency selection) (port exit : Vertex)
    (failure : ∃ outside, Failure adjacency selection port outside)
    (hhigh : High adjacency selection port) (hexit : core exit)
    (hboundary : ∀ neighbor, adjacency port neighbor → ¬ block neighbor → neighbor = exit)
    (hprotectedOmitted : ∀ outside, block outside → ¬ selection outside →
      adjacency outside port →
      TwoAt adjacency (fun vertex => selection vertex ∧ vertex ≠ port) outside)
    (hprotectedSelected : ∀ neighbor, block neighbor → selection neighbor →
      adjacency port neighbor → ∃ replacement, selection replacement ∧
        replacement ≠ port ∧ adjacency neighbor replacement)
    (hexitNeighbors : ∀ vertex, adjacency exit vertex → vertex ≠ port → core vertex) :
    ∃ outside, core outside ∧ Failure adjacency selection port outside ∧
      (outside = exit ∨ (¬ adjacency outside port ∧
        OnlyNeighbor adjacency selection outside exit ∧
        OnlyNeighbor adjacency selection exit port)) := by
  obtain ⟨outside, hfailure⟩ := failure
  by_cases hedge : adjacency outside port
  · have hexternal : ¬ block outside := by
      intro hinternal
      exact hfailure.2 (hprotectedOmitted outside hinternal hfailure.1 hedge)
    have hequal := hboundary outside (hsymmetric _ _ hedge) hexternal
    exact ⟨outside, hequal ▸ hexit, hfailure, Or.inl hequal⟩
  · have hshape := (failure_iff_shapes adjacency selection hforms port outside
      hhigh.1 hfailure.1).mp hfailure
    rcases hshape with honly | ⟨hadjacent, _⟩ | ⟨_, support, houtsideOnly, hsupportOnly⟩
    · exact False.elim (hedge honly.1)
    · exact False.elim (hedge hadjacent)
    · have hexternal : ¬ block support := by
        intro hinternal
        obtain ⟨replacement, hr, hne, ha⟩ := hprotectedSelected support hinternal
          houtsideOnly.2.1 (hsymmetric _ _ hsupportOnly.1)
        exact hne (hsupportOnly.2.2 replacement hr ha)
      have hequal := hboundary support (hsymmetric _ _ hsupportOnly.1) hexternal
      subst support
      have hdifferent : outside ≠ port := fun hequal => hfailure.1 (hequal ▸ hhigh.1)
      have hcore := hexitNeighbors outside (hsymmetric _ _ houtsideOnly.1) hdifferent
      exact ⟨outside, hcore, hfailure, Or.inr ⟨hedge, houtsideOnly, hsupportOnly⟩⟩

end

theorem exported_owner_unique {Vertex : Type}
    (inside ambient : Vertex → Vertex → Prop) (core port selection : Vertex → Prop)
    (first second firstBoundary secondBoundary outside : Vertex)
    (hfirst : ExportWitness inside ambient core port selection first firstBoundary outside)
    (hsecond : ExportWitness inside ambient core port selection second secondBoundary outside)
    (hcore : core second) (hselected : selection second) : first = second := by
  have hboundary : secondBoundary = firstBoundary := hfirst.2.2.2.2.2.2.2.2
    secondBoundary hsecond.2.2.2.2.1 hsecond.2.2.1
  have hedge : inside firstBoundary second := hboundary ▸ hsecond.2.2.2.1
  exact (hfirst.2.2.2.2.2.2.1 second hcore hselected hedge).symm

end Omega.StarForming
