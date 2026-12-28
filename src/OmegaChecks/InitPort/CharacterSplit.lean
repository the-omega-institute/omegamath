module
public import OmegaChecks.InitPort.CertifiedFunction
public import Init.Data.String.Lemmas.Pattern.Split.Char
import Init.Data.String.Lemmas.Pattern.Char
import Init.Data.String.Lemmas.Pattern.Pred
import Init.Data.String.Termination
import Init.Data.String.Lemmas.Order

/-! Splitting on a character test advances by one character in both recursive branches. -/

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model
namespace OmegaChecks.InitPort.CharacterSplit

@[expose] public noncomputable def boolReference (p : Char → Bool) {s : Slice}
    (f curr : s.Pos) (hle : f ≤ curr) := Model.split p f curr hle

@[expose] public noncomputable def charReference (c : Char) {s : Slice}
    (f curr : s.Pos) (hle : f ≤ curr) := Model.split c f curr hle

@[expose] public noncomputable def predReference (p : Char → Prop) [DecidablePred p] {s : Slice}
    (f curr : s.Pos) (hle : f ≤ curr) := Model.split p f curr hle

public noncomputable def split (p : Char → Bool) {s : Slice} (f curr : s.Pos) (hle : f ≤ curr) :
    List s.Subslice :=
  (String.Slice.Pos.wellFounded_gt (s := s)).fix
    (C := fun curr => ∀ f : s.Pos, f ≤ curr → List s.Subslice)
    (fun curr rec f le =>
      if h : curr = s.endPos then [s.subslice f curr le]
      else if p (curr.get h) then
        s.subslice f curr le :: rec (curr.next h) Pos.lt_next _ (Nat.le_refl _)
      else rec (curr.next h) Pos.lt_next f (Nat.le_trans le Pos.le_next)) curr f hle

public theorem splitStep (p : Char → Bool) {s : Slice} (f curr : s.Pos) (hle : f ≤ curr) :
    split p f curr hle =
      if h : curr = s.endPos then [s.subslice f curr hle]
      else if p (curr.get h) then
        s.subslice f curr hle :: split p (curr.next h) (curr.next h) (Nat.le_refl _)
      else split p f (curr.next h) (Nat.le_trans hle Pos.le_next) := by
  unfold split
  rw [WellFounded.fix_eq]

/-- The two public matching rules determine every suffix of a split on a one-character test. -/
private theorem splitAt {ρ : Type} (pat : ρ) [PatternModel pat] [StrictPatternModel pat]
    (test : Char → Bool) {s : Slice}
    (accept : ∀ {pos : s.Pos} {h : pos ≠ s.endPos},
      test (pos.get h) = true → IsLongestMatchAt pat pos (pos.next h))
    (reject : ∀ {pos : s.Pos} {h : pos ≠ s.endPos}, test (pos.get h) = false → ¬ MatchesAt pat pos)
    (f curr : s.Pos) (hle : f ≤ curr) :
    Model.split pat f curr hle = split test f curr hle := by
  induction curr using String.Slice.Pos.next_induction generalizing f with
  | endPos => rw [Model.split_endPos, splitStep, dite_eq_left rfl]
  | next curr h ih =>
    rw [splitStep, dite_eq_right h]
    cases check : test (curr.get h) with
    | true =>
      rw [ite_eq_left rfl, Model.split_eq_of_isLongestMatchAt (accept check)]
      exact congrArg (List.cons _) (ih _ _)
    | false =>
      rw [ite_eq_right Bool.false_ne_true, Model.split_eq_next_of_not_matchesAt h (reject check)]
      exact ih _ _

public theorem boolAgreement : @boolReference = @split := by
  funext p s f curr h
  exact splitAt p p (fun yes => CharPred.isLongestMatchAt_of_get yes)
    (fun no => CharPred.not_matchesAt_of_get no) f curr h

public noncomputable def charSplit (c : Char) {s : Slice} (f curr : s.Pos) (hle : f ≤ curr) :=
  split (· == c) f curr hle

public theorem charAgreement : @charReference = @charSplit := by
  funext c s f curr h
  exact splitAt c (· == c) (fun yes => Model.Char.isLongestMatchAt_of_get_eq (eq_of_beq yes))
    (fun no => Model.Char.not_matchesAt_of_get_ne (ne_of_beq_false no)) f curr h

public noncomputable def predSplit (p : Char → Prop) [DecidablePred p] {s : Slice}
    (f curr : s.Pos) (hle : f ≤ curr) := split (decide <| p ·) f curr hle

public theorem predAgreement : @predReference = @predSplit := by
  funext p d s f curr h
  exact splitAt p (decide <| p ·) (fun yes => CharPred.Decidable.isLongestMatchAt_of_get (of_decide_eq_true yes))
    (fun no => CharPred.Decidable.not_matchesAt_of_get (of_decide_eq_false no)) f curr h

end OmegaChecks.InitPort.CharacterSplit
