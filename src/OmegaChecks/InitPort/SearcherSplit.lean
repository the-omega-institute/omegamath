module
public import OmegaChecks.InitPort.CertifiedFunction
public import Init.Data.String.Lemmas.Pattern.TakeDrop.Basic
public import Init.Data.String.Lemmas.Pattern.Split.Basic
import all Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.Iterators.Lemmas.Consumers.Collect

/-! The terminal suffix is empty and a finite lawful searcher determines the split of the entire slice. -/

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model
namespace OmegaChecks.InitPort.SearcherSplit

@[expose] public noncomputable def terminalReference {ρ : Type} (pat : ρ) [PatternModel pat]
    [StrictPatternModel pat] {s : Slice} (f : s.Pos) (le : f ≤ s.endPos) :=
  Model.split pat f s.endPos le

public def terminal : type_of% @terminalReference :=
  fun {_} _ _ _ {s} f le => [s.subslice f s.endPos le]

public theorem terminalAgreement : @terminalReference = @terminal := by
  funext ρ pat model strict s f le
  exact Model.split_endPos

@[expose] public noncomputable def searchReference {ρ : Type} (pat : ρ) [PatternModel pat]
    [StrictPatternModel pat] {σ : Slice → Type} [ToForwardSearcher pat σ]
    [∀ s, Std.Iterator (σ s) Id (SearchStep s)] [∀ s, Std.Iterators.Finite (σ s) Id]
    [LawfulToForwardSearcherModel pat] (s : Slice) (le : s.startPos ≤ s.startPos) :=
  Model.split pat s.startPos s.startPos le

public def search : type_of% @searchReference :=
  fun {_} pat _ _ {_} _ _ _ _ s _ =>
    splitFromSteps s.startPos (ToForwardSearcher.toSearcher pat s).ensureTermination.toList

public theorem searchAgreement : @searchReference = @search := by
  funext ρ pat model strict σ searcher iter finite law s le
  unfold searchReference search
  rw [Std.Iter.toList_ensureTermination,
    ← toList_splitToSubslice_eq_splitFromSteps, toList_splitToSubslice_eq_modelSplit]

@[expose] public noncomputable def forwardReference {ρ : Type} (pat : ρ) [PatternModel pat]
    [StrictPatternModel pat] [ForwardPattern pat] [LawfulForwardPatternModel pat] {s : Slice}
    (first curr : s.Pos) (le : first ≤ curr) := Model.split pat first curr le

/-- A lawful forward matcher determines the split from any two valid positions. -/
public noncomputable def forward {ρ : Type} (pat : ρ) [PatternModel pat]
    [StrictPatternModel pat] [ForwardPattern pat] [LawfulForwardPatternModel pat] {s : Slice}
    (first curr : s.Pos) (le : first ≤ curr) : List s.Subslice :=
  (String.Slice.Pos.wellFounded_gt (s := s)).fix
    (C := fun curr => ∀ first : s.Pos, first ≤ curr → List s.Subslice)
    (fun curr rec first le =>
      if endPos : curr = s.endPos then [s.subslice first curr le]
      else
        match hit : curr.skip? pat with
        | some stop =>
          s.subslice first curr le :: rec stop (Pos.skip?_eq_some_iff.mp hit).lt stop (Nat.le_refl _)
        | none => rec (curr.next endPos) Pos.lt_next first (Nat.le_trans le Pos.le_next)) curr first le

private theorem forwardAt {ρ : Type} (pat : ρ) [PatternModel pat] [StrictPatternModel pat]
    [ForwardPattern pat] [LawfulForwardPatternModel pat] {s : Slice} (first curr : s.Pos) (le : first ≤ curr) :
    Model.split pat first curr le = forward pat first curr le := by
  induction curr using WellFounded.induction (String.Slice.Pos.wellFounded_gt (s := s)) generalizing first with
  | h curr ih =>
    unfold forward
    rw [WellFounded.fix_eq]
    by_cases endPos : curr = s.endPos
    · subst curr
      rw [Model.split_endPos, dite_eq_left rfl]
    · rw [dite_eq_right endPos]
      split
      next stop hit =>
        have longest := Pos.skip?_eq_some_iff.mp hit
        rw [Model.split_eq_of_isLongestMatchAt longest]
        exact congrArg (List.cons _) (ih stop longest.lt stop (Nat.le_refl _))
      next miss =>
        rw [Model.split_eq_next_of_not_matchesAt endPos (Pos.skip?_eq_none_iff.mp miss)]
        exact ih _ Pos.lt_next first _

public theorem forwardAgreement : @forwardReference = @forward := by
  funext ρ pat model strict inst law s first curr le
  exact forwardAt pat first curr le

end OmegaChecks.InitPort.SearcherSplit
