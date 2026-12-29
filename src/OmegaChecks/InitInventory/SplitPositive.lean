module
public import OmegaChecks.InitInventory.StringPatterns
import all OmegaChecks.InitInventory.StringPatterns

/-! The positive splitting equation observes one long match or two short matches on the same ASCII string. -/
open String.Slice.Pattern.Model
namespace OmegaChecks.InitInventory.SplitPositive

private def letters := "aa".toSlice

private def mid : letters.Pos := letters.startPos.next (by decide)

@[instance_reducible] private def model (P : Prop) : PatternModel () :=
  ⟨fun t => (P ∧ t.utf8ByteSize = 2) ∨ (¬ P ∧ t.utf8ByteSize = 1)⟩

private theorem strict (P : Prop) : letI := model P; StrictPatternModel () := by
  letI := model P
  exact ⟨fun h => h.elim (fun hp => (by decide : (0 : Nat) ≠ 2) hp.2)
    (fun hn => (by decide : (0 : Nat) ≠ 1) hn.2)⟩

private theorem whole (P : Prop) (h : P) :
    @IsLongestMatchAt _ () (model P) letters letters.startPos letters.endPos := by
  letI := model P
  exact ⟨by decide, ⟨⟨Or.inl ⟨h, by decide⟩⟩, fun q beyond _ =>
    Nat.not_lt_of_ge q.isValidForSlice.le_utf8ByteSize beyond⟩⟩

private theorem second (P : Prop) (h : ¬ P) :
    @IsLongestMatchAt _ () (model P) letters mid letters.endPos := by
  letI := model P
  exact ⟨by decide, ⟨⟨Or.inr ⟨h, by decide⟩⟩, fun q beyond _ =>
    Nat.not_lt_of_ge q.isValidForSlice.le_utf8ByteSize beyond⟩⟩

private theorem first (P : Prop) (h : ¬ P) :
    @IsLongestMatchAt _ () (model P) letters letters.startPos mid := by
  letI := model P
  refine ⟨by decide, ⟨⟨Or.inr ⟨h, by decide⟩⟩, ?_⟩⟩
  intro q beyond hit
  have low : 2 ≤ q.offset.byteIdx := beyond
  have high : q.offset.byteIdx ≤ 2 := q.isValidForSlice.le_utf8ByteSize
  have atEnd : q = (letters.sliceFrom letters.startPos).endPos :=
    String.Slice.Pos.ext (String.Pos.Raw.ext (Nat.le_antisymm high low))
  cases hit.matches_copy with
  | inl hp => exact h hp.1
  | inr hn =>
    rw [atEnd] at hn
    exact (by decide : (2 : Nat) ≠ 1) hn.2

/-- The positive clause of the official splitting equation, parametrized by the splitter. -/
public abbrev PositiveLaw (split : type_of% @String.Slice.Pattern.Model.split) : Prop :=
  ∀ {ρ : Type} {pat : ρ} [PatternModel pat] [StrictPatternModel pat]
    {s : String.Slice} {first start stop : s.Pos} {hle}, IsLongestMatchAt pat start stop →
      split pat first start hle = s.subslice first start hle :: split pat stop stop (Nat.le_refl _)

/-- One long match adds one segment to the result at the end, and two short matches add two.
The endpoint result is shared by both computations. -/
public def decideNegOfPositive (split : type_of% @String.Slice.Pattern.Model.split)
    (positive : PositiveLaw split) (P : Prop) : Decidable (¬ P) := by
  letI := model P
  letI := strict P
  let count (q : letters.Pos) := (split () q q (Nat.le_refl _)).length
  have one {a b : letters.Pos} (hit : IsLongestMatchAt () a b) :
      count a = (count b).succ := congrArg List.length (positive (first := a) hit)
  by_cases single : count letters.startPos = (count letters.endPos).succ
  · apply isFalse
    intro no
    have two := (one (first P no)).trans (congrArg Nat.succ (one (second P no)))
    exact Nat.ne_of_lt (Nat.lt_succ_self _) (Nat.succ.inj (single.symm.trans two))
  · exact isTrue fun yes => single (one (whole P yes))

public theorem weakEMOfPositive (split : type_of% @String.Slice.Pattern.Model.split)
    (positive : PositiveLaw split) : OmegaChecks.InitInventory.StringPatterns.WeakExcludedMiddle :=
  fun p => @Decidable.em (¬p) (decideNegOfPositive split positive p)

example : PositiveLaw (@String.Slice.Pattern.Model.split) =
    (type_of% @String.Slice.Pattern.Model.split_eq_of_isLongestMatchAt) := rfl

/-- The three endpoint and miss equations in the original types of the pinned split module. -/
public abbrev EndAndMissLaws (split : type_of% @String.Slice.Pattern.Model.split) : Prop :=
  (∀ {ρ : Type} {pat : ρ} [PatternModel pat] [StrictPatternModel pat]
    {s : String.Slice} {first : s.Pos}, split pat first s.endPos (String.Slice.Pos.le_endPos _) =
      [s.subslice first s.endPos (String.Slice.Pos.le_endPos _)]) ∧
  (∀ {ρ : Type} {pat : ρ} [PatternModel pat] [StrictPatternModel pat]
    {s : String.Slice} {first start : s.Pos} (stop : s.Pos) (h : start ≤ stop) {le}
    (_ : ∀ p, start ≤ p → p < stop → ¬ MatchesAt pat p),
      split pat first start le = split pat first stop (Nat.le_trans le h)) ∧
  (∀ {ρ : Type} {pat : ρ} [PatternModel pat] [StrictPatternModel pat]
    {s : String.Slice} {first start : s.Pos} {le} (h : start ≠ s.endPos) (_ : ¬ MatchesAt pat start),
      split pat first start le = split pat first (start.next h) (Nat.le_trans le (Nat.le_of_lt String.Slice.Pos.lt_next)))

example : EndAndMissLaws (@String.Slice.Pattern.Model.split) =
    ((type_of% @split_endPos) ∧ (type_of% @split_eq_of_not_matchesAt) ∧
      (type_of% @split_eq_next_of_not_matchesAt)) := rfl

/-- Returning one suffix satisfies all three equations. A pattern that matches the whole of
`aa` demands two segments from the positive equation at the same input. -/
public theorem endAndMissAllowIncorrectSplit :
    ∃ split : type_of% @String.Slice.Pattern.Model.split, EndAndMissLaws split ∧ ¬ PositiveLaw split := by
  let suffix : type_of% @String.Slice.Pattern.Model.split :=
    fun {_} _ _ _ {s} first _ _ => [s.subslice first s.endPos (String.Slice.Pos.le_endPos _)]
  refine ⟨@suffix, ⟨by intros; rfl, by intros; rfl, by intros; rfl⟩, ?_⟩
  intro positive
  letI := model True
  letI := strict True
  have equation := positive (first := letters.startPos) (hle := Nat.le_refl _) (whole True trivial)
  exact (by decide : (1 : Nat) ≠ 2) (congrArg List.length equation)

end OmegaChecks.InitInventory.SplitPositive
