module
public import Init.Data.Iterators.Combinators.Attach
import all Init.Data.Iterators.Combinators.Attach
import all Init.Data.Iterators.Combinators.Monadic.Attach
open Std Std.Iterators
open Std.Iterators.Types
namespace OmegaChecks.InitPort.Alternatives
universe w w'
/-- A skip of the attached iterator carries a skip of its underlying iterator. -/
public def Std.Iterators.Types.Attach.instProductivenessRelation {α β : Type w} {m : Type w → Type w'} [Monad m]
    [Iterator α m β] [Productive α m] {P : β → Prop} :
    ProductivenessRelation (Attach α m P) m where
  Rel := InvImage WellFoundedRelation.rel fun it => it.internalState.inner.finitelyManySkips
  wf := InvImage.wf _ WellFoundedRelation.wf
  subrelation {it it'} h := by
    apply Relation.TransGen.single
    obtain ⟨step, hs⟩ := h
    cases step using PlausibleIterStep.casesOn
    · cases hs
    · cases hs
      assumption
    · cases hs

/-- A successor step projects to the same successor in the underlying iterator. -/
public def Std.Iterators.Types.Attach.instFinitenessRelation {α β : Type w} {m : Type w → Type w'} [Monad m]
    [Iterator α m β] [Finite α m] {P : β → Prop} :
    FinitenessRelation (Attach α m P) m where
  Rel := InvImage WellFoundedRelation.rel fun it => it.internalState.inner.finitelyManySteps
  wf := InvImage.wf _ WellFoundedRelation.wf
  subrelation {it it'} h := by
    apply Relation.TransGen.single
    obtain ⟨step, hs, inner, hi⟩ := h
    cases inner using PlausibleIterStep.casesOn
    all_goals subst step
    all_goals cases hs
    case yield.refl =>
      rename_i next out holds
      exact ⟨.yield next out, rfl, holds⟩
    case skip.refl =>
      rename_i next holds
      exact ⟨.skip next, rfl, holds⟩

public theorem Std.Iter.attachWith._proof_2 : type_of% @_root_.Std.Iter.attachWith._proof_2 := by
  intro α β iter it P h out plausible
  exact h out (_root_.Std.Iter.isPlausibleIndirectOutput_iff_isPlausibleIndirectOutput_toIterM.mpr plausible)

end OmegaChecks.InitPort.Alternatives
