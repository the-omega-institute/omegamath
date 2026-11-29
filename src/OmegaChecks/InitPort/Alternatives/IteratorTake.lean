module
public import OmegaChecks.InitPort.Alternatives.Collect.Steps
public import Init.Data.Iterators.Combinators.Monadic.Take
import all Init.Data.Iterators.Combinators.Monadic.Take
import all OmegaChecks.InitPort.Alternatives.Collect.Steps
open Std Std.Iterators Std.Iterators.Types
namespace OmegaChecks.InitPort.Alternatives

public theorem Std.Iterators.Types.Take.PlausibleStep._proof_2 :
    type_of% @_root_.Std.Iterators.Types.Take.PlausibleStep._proof_2 := by
  intro α m β iter it ne pos
  exact Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne pos (fun h => ne h.symm))

public theorem Std.Iterators.Types.Take.instIterator._proof_4 :
    type_of% @_root_.Std.Iterators.Types.Take.instIterator._proof_4 := by
  intro α m β iter it ne pos
  exact Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne pos (fun h => ne h.symm))

public theorem Std.IterM.take.surjective_of_zero_lt :
    type_of% @_root_.Std.IterM.take.surjective_of_zero_lt := by
  intro α m β inst it hp
  obtain ⟨⟨count, inner, finite⟩⟩ := it
  cases count with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ count => exact ⟨inner, count, rfl⟩

public theorem Std.Iterators.Types.Take.rel_of_zero_of_inner._proof_2 :
    type_of% @_root_.Std.Iterators.Types.Take.rel_of_zero_of_inner._proof_2 := by
  intro α m β inst it it' eq pos
  exact Nat.not_lt_zero _ (eq ▸ pos)

/-- At a positive countdown a yield decreases the count. At zero the state carries
finiteness of the inner iterator, so both yields and skips descend on its steps. -/
public theorem Std.Iterators.Types.Take.instFinite : type_of% @_root_.Std.Iterators.Types.Take.instFinite := by
  intro α m β mon iter prod
  apply Finite.of_finitenessRelation
  refine { Rel := Std.Iterators.Types.Take.Rel m, wf := Std.Iterators.Types.Take.instFinitenessRelation._proof_1, subrelation := ?_ }
  intro it next edge
  obtain ⟨step, hs, hp⟩ := edge
  cases hp with
  | yield h ne =>
    cases hs
    rcases it.internalState.finite with pos | hf
    · exact Or.inl (Nat.sub_lt pos (Nat.zero_lt_succ _))
    · rcases Nat.eq_zero_or_pos it.internalState.countdown with hn | pos
      · exact Or.inr ⟨(congrArg (fun n => n - 1) hn).trans hn.symm,
          Or.inr ⟨hf, Relation.TransGen.single ⟨_, rfl, h⟩⟩⟩
      · exact Or.inl (Nat.sub_lt pos (Nat.zero_lt_succ _))
  | skip h ne =>
    cases hs
    exact Or.inr ⟨rfl, Or.inl (IterM.TerminationMeasures.Productive.rel_of_skip h)⟩
  | done h => cases hs
  | depleted h => cases hs

end OmegaChecks.InitPort.Alternatives
