module
public import OmegaChecks.InitInventory.StringPatterns
public import Init.Data.String.Lemmas.Pattern.TakeDrop.Basic
public import OmegaChecks.InitPort.StrictReplay
import all OmegaChecks.InitInventory.StringPatterns

/-! Decidability of the pattern language is equivalent to having a lawful forward
or backward matcher. A query on a complete input tests whether the whole string
is in the language. Finite enumeration supplies the converse implementations.
The public success specifications give pointwise correspondence with the opaque
pinned selectors. For arbitrary languages the four existential statements below
are equivalent to excluded middle, which fails in the propositional model
`OmegaChecks.InitBoundaries.TwoWorlds.countermodel`. -/

namespace OmegaChecks.InitInventory.StringPatterns
open String.Slice.Pattern String.Slice.Pattern.Model

section
variable {ρ : Type} (pat : ρ) [PatternModel pat]

/-- A prefix matcher recognizes the whole input precisely when it returns its end. -/
@[instance_reducible] public def languageOfForward [ForwardPattern pat] [LawfulForwardPatternModel pat] :
    DecidablePred (PatternModel.Matches pat) := fun t =>
  decidable_of_iff (ForwardPattern.skipPrefix? pat t.toSlice = some t.toSlice.endPos) (by
    refine (LawfulForwardPatternModel.skipPrefix?_eq_some_iff _).trans ⟨fun h => ?_, fun h => ?_⟩
    · simpa only [String.Slice.sliceTo_endPos, String.copy_toSlice] using h.isMatch.matches_copy
    · exact ⟨⟨by simpa only [String.Slice.sliceTo_endPos, String.copy_toSlice] using h⟩,
        fun _ lt => (String.Slice.Pos.not_endPos_lt lt).elim⟩)

@[instance_reducible] public def languageOfBackward [BackwardPattern pat] [LawfulBackwardPatternModel pat] :
    DecidablePred (PatternModel.Matches pat) := fun t =>
  decidable_of_iff (BackwardPattern.skipSuffix? pat t.toSlice = some t.toSlice.startPos) (by
    refine (LawfulBackwardPatternModel.skipSuffix?_eq_some_iff _).trans ⟨fun h => ?_, fun h => ?_⟩
    · simpa only [String.Slice.sliceFrom_startPos, String.copy_toSlice] using h.isRevMatch.matches_copy
    · exact ⟨⟨by simpa only [String.Slice.sliceFrom_startPos, String.copy_toSlice] using h⟩,
        fun _ lt => (String.Slice.Pos.not_lt_startPos lt).elim⟩)

/-- Starting the finite search at the left boundary implements the full forward API. -/
@[implicit_reducible] public def forwardPattern [DecidablePred (PatternModel.Matches pat)] : ForwardPattern pat where
  skipPrefix? s := (forwardOfDecidable pat s.startPos).val

public theorem forwardLaw [DecidablePred (PatternModel.Matches pat)] :
    @LawfulForwardPatternModel _ pat (forwardPattern pat) _ := by
  letI := forwardPattern pat
  exact {
    skipPrefixOfNonempty?_eq := fun _ => rfl
    startsWith_eq := fun _ => rfl
    skipPrefix?_eq_some_iff := fun {s} pos =>
      ((forwardOfDecidable pat s.startPos).property pos).trans isLongestMatchAt_startPos_iff
  }

@[implicit_reducible] public def backwardPattern [DecidablePred (PatternModel.Matches pat)] : BackwardPattern pat where
  skipSuffix? s := (backwardOfDecidable pat s.endPos).val

public theorem backwardLaw [DecidablePred (PatternModel.Matches pat)] :
    @LawfulBackwardPatternModel _ pat (backwardPattern pat) _ := by
  letI := backwardPattern pat
  exact {
    skipSuffixOfNonempty?_eq := fun _ => rfl
    endsWith_eq := fun _ => rfl
    skipSuffix?_eq_some_iff := fun {s} pos =>
      ((backwardOfDecidable pat s.endPos).property pos).trans isLongestRevMatchAt_endPos_iff
  }

end

public theorem forwardAgrees {ρ : Type} (pat : ρ) [PatternModel pat]
    [DecidablePred (PatternModel.Matches pat)] [ForwardPattern pat] [LawfulForwardPatternModel pat]
    {s : String.Slice} (a : s.Pos) : (forwardOfDecidable pat a).val = a.skip? pat :=
  Option.ext fun q => ((forwardOfDecidable pat a).property q).trans Pos.skip?_eq_some_iff.symm

public theorem backwardAgrees {ρ : Type} (pat : ρ) [PatternModel pat]
    [DecidablePred (PatternModel.Matches pat)] [BackwardPattern pat] [LawfulBackwardPatternModel pat]
    {s : String.Slice} (b : s.Pos) : (backwardOfDecidable pat b).val = b.revSkip? pat :=
  Option.ext fun q => ((backwardOfDecidable pat b).property q).trans Pos.revSkip?_eq_some_iff.symm

public theorem forwardPinned {ρ : Type} (pat : ρ) [PatternModel pat] [DecidablePred (PatternModel.Matches pat)]
    {s : String.Slice} (a : s.Pos) : (forwardOfDecidable pat a).val = matchAt? pat a :=
  Option.ext fun q => ((forwardOfDecidable pat a).property q).trans matchAt?_eq_some_iff.symm

public theorem backwardPinned {ρ : Type} (pat : ρ) [PatternModel pat] [DecidablePred (PatternModel.Matches pat)]
    {s : String.Slice} (b : s.Pos) : (backwardOfDecidable pat b).val = revMatchAt? pat b :=
  Option.ext fun q => ((backwardOfDecidable pat b).property q).trans revMatchAt?_eq_some_iff.symm

/-- A selector constrained only on failure may return the queried position on success. -/
private def failureResult {α : Type} (fallback : α) (p : Prop) [Decidable (¬ p)] : Option α :=
  if ¬ p then none else some fallback

private theorem failureResult_eq_none {α : Type} (fallback : α) (p : Prop) [Decidable (¬ p)] :
    failureResult fallback p = none ↔ ¬ p := by
  unfold failureResult
  split
  next h => exact ⟨fun _ => h, fun _ => rfl⟩
  next h => exact ⟨(fun e => nomatch e), fun n => (h n).elim⟩

public theorem forwardFailureIff :
    (∃ find : type_of% @matchAt?,
      ∀ {ρ : Type} {pat : ρ} [PatternModel pat] {s : String.Slice} {a : s.Pos},
        find pat a = none ↔ ¬ MatchesAt pat a) ↔ Nonempty ((P : Prop) → Decidable (¬ P)) := by
  constructor
  · rintro ⟨find, correct⟩
    exact ⟨decidableNegOfForwardFailure find correct⟩
  · rintro ⟨d⟩
    exact ⟨fun pat _ _ a => @failureResult _ a (MatchesAt pat a) (d _),
      fun {ρ pat _ s a} => @failureResult_eq_none _ a (MatchesAt pat a) (d _)⟩

public theorem backwardFailureIff :
    (∃ find : type_of% @revMatchAt?,
      ∀ {ρ : Type} {pat : ρ} [PatternModel pat] {s : String.Slice} {b : s.Pos},
        find pat b = none ↔ ¬ RevMatchesAt pat b) ↔ Nonempty ((P : Prop) → Decidable (¬ P)) := by
  constructor
  · rintro ⟨find, correct⟩
    exact ⟨decidableNegOfBackwardFailure find correct⟩
  · rintro ⟨d⟩
    exact ⟨fun pat _ _ b => @failureResult _ b (RevMatchesAt pat b) (d _),
      fun {ρ pat _ s b} => @failureResult_eq_none _ b (RevMatchesAt pat b) (d _)⟩

private theorem stableMatch {α : Type} [DecidableEq α] {x y : α} {p : Prop} (e : x = y ↔ p) :
    x = y ↔ ¬¬ p :=
  ⟨fun h no => no (e.mp h), fun nn =>
    if h : x = y then h else False.elim (nn (fun yes => h (e.mpr yes)))⟩

/-- Agreement for every lawful forward matcher has exactly the strength of a
decision procedure for negated propositions. The selector takes no matcher. -/
public theorem forwardSkipIff :
    (∃ find : type_of% @matchAt?, ∀ {ρ : Type} {pat : ρ} [PatternModel pat]
      [ForwardPattern pat] [LawfulForwardPatternModel pat] {s : String.Slice} {a : s.Pos},
      a.skip? pat = find pat a) ↔
      Nonempty ((P : Prop) → Decidable (¬ P)) := by
  constructor
  · rintro ⟨find, agree⟩
    refine ⟨fun P => ?_⟩
    let s := "a".toSlice
    letI : PatternModel () := ⟨fun _ => P⟩
    cases result : find () s.startPos with
    | none =>
      apply isTrue
      intro hp
      letI : DecidablePred (PatternModel.Matches ()) := fun _ => isTrue hp
      letI := forwardPattern ()
      letI := forwardLaw ()
      have hit : IsLongestMatchAt () s.startPos s.endPos :=
        isLongestMatchAt_startPos_iff.mpr ⟨⟨hp⟩, fun _ lt => (String.Slice.Pos.not_endPos_lt lt).elim⟩
      have yes : s.startPos.skip? () = some s.endPos := Pos.skip?_eq_some_iff.mpr hit
      have no : s.startPos.skip? () = none := (@agree Unit () _ _ _ s s.startPos).trans result
      cases yes.symm.trans no
    | some q =>
      apply isFalse
      intro hn
      letI : DecidablePred (PatternModel.Matches ()) := fun _ => isFalse hn
      letI := forwardPattern ()
      letI := forwardLaw ()
      have yes : s.startPos.skip? () = some q := (@agree Unit () _ _ _ s s.startPos).trans result
      exact hn (Pos.skip?_eq_some_iff.mp yes).isLongestMatch_sliceFrom.isMatch.matches_copy
  · rintro ⟨decideNeg⟩
    refine ⟨(fun {_} pat _ {s} a =>
      selectPosition (s := s) (fun q => ¬¬ IsLongestMatchAt pat a q)
        (fun q => decideNeg (¬ IsLongestMatchAt pat a q))), ?_⟩
    intro ρ pat model matcher lawful s a
    let p := fun q : s.Pos => ¬¬ IsLongestMatchAt pat a q
    have test (q : s.Pos) : a.skip? pat = some q ↔ p q := stableMatch Pos.skip?_eq_some_iff
    have unique : ∀ {a b}, p a → p b → a = b := fun {a b} ha hb =>
      Option.some.inj (((test a).mpr ha).symm.trans ((test b).mpr hb))
    exact Option.ext fun q => (test q).trans
      (selectPosition_spec p (fun r => decideNeg (¬ IsLongestMatchAt pat a r)) unique q).symm

/-- The reverse agreement has the same strength with the pinned reverse selector. -/
public theorem backwardSkipIff :
    (∃ find : type_of% @revMatchAt?, ∀ {ρ : Type} {pat : ρ} [PatternModel pat]
      [BackwardPattern pat] [LawfulBackwardPatternModel pat] {s : String.Slice} {b : s.Pos},
      b.revSkip? pat = find pat b) ↔
      Nonempty ((P : Prop) → Decidable (¬ P)) := by
  constructor
  · rintro ⟨find, agree⟩
    refine ⟨fun P => ?_⟩
    let s := "a".toSlice
    letI : PatternModel () := ⟨fun _ => P⟩
    cases result : find () s.endPos with
    | none =>
      apply isTrue
      intro hp
      letI : DecidablePred (PatternModel.Matches ()) := fun _ => isTrue hp
      letI := backwardPattern ()
      letI := backwardLaw ()
      have hit : IsLongestRevMatchAt () s.startPos s.endPos :=
        isLongestRevMatchAt_endPos_iff.mpr ⟨⟨hp⟩, fun _ lt => (String.Slice.Pos.not_lt_startPos lt).elim⟩
      have yes : s.endPos.revSkip? () = some s.startPos := Pos.revSkip?_eq_some_iff.mpr hit
      have no : s.endPos.revSkip? () = none := (@agree Unit () _ _ _ s s.endPos).trans result
      cases yes.symm.trans no
    | some q =>
      apply isFalse
      intro hn
      letI : DecidablePred (PatternModel.Matches ()) := fun _ => isFalse hn
      letI := backwardPattern ()
      letI := backwardLaw ()
      have yes : s.endPos.revSkip? () = some q := (@agree Unit () _ _ _ s s.endPos).trans result
      exact hn (Pos.revSkip?_eq_some_iff.mp yes).isLongestRevMatch_sliceTo.isRevMatch.matches_copy
  · rintro ⟨decideNeg⟩
    refine ⟨(fun {_} pat _ {s} b =>
      selectPosition (s := s) (fun q => ¬¬ IsLongestRevMatchAt pat q b)
        (fun q => decideNeg (¬ IsLongestRevMatchAt pat q b))), ?_⟩
    intro ρ pat model matcher lawful s b
    let p := fun q : s.Pos => ¬¬ IsLongestRevMatchAt pat q b
    have test (q : s.Pos) : b.revSkip? pat = some q ↔ p q := stableMatch Pos.revSkip?_eq_some_iff
    have unique : ∀ {a b}, p a → p b → a = b := fun {a b} ha hb =>
      Option.some.inj (((test a).mpr ha).symm.trans ((test b).mpr hb))
    exact Option.ext fun q => (test q).trans
      (selectPosition_spec p (fun r => decideNeg (¬ IsLongestRevMatchAt pat r b)) unique q).symm

open Lean InitKernelPort OmegaChecks.InitPort in
/-- Bind the two reported consequences to the complete pinned laws, abstracting
just the missing selector. Emit a witness only after strict empty-kernel replay. -/
public def replaySkipAgreements (official source strict : Environment) : IO (NameMap Name) := do
  let owner := `Init.Data.String.Lemmas.Pattern.TakeDrop.Basic
  unless (strict.getModuleIdx? `OmegaInit.Data.String.Lemmas.Pattern.TakeDrop.Basic).isSome &&
      (strict.getModuleIdx? `OmegaInit.Data.String.Lemmas.Iterate).isSome do
    return {}
  let selectorOwner := `Init.Data.String.Lemmas.Pattern.Basic
  let witnessOwner := `OmegaChecks.InitInventory.StringPatternMatchers
  let decision := mkApp (mkConst ``Nonempty [.succ .zero]) <|
    .forallE `P (.sort .zero) (mkApp (mkConst ``Decidable) (mkApp (mkConst ``Not) (.bvar 0))) .default
  let mut witnesses : NameMap Name := {}
  for (selector, name, witness) in [
      (``matchAt?, ``Pos.skip?_eq_matchAt?, ``forwardSkipIff),
      (``revMatchAt?, ``Pos.revSkip?_eq_revMatchAt?, ``backwardSkipIff)] do
    let some (.defnInfo op) := official.find? selector | throw <| IO.userError s!"missing selector {selector}"
    let some (.thmInfo law) := official.find? name | throw <| IO.userError s!"missing skip law {name}"
    let some (.thmInfo proof) := source.find? witness | throw <| IO.userError s!"missing witness {witness}"
    unless op.levelParams.isEmpty && law.levelParams.isEmpty && proof.levelParams.isEmpty &&
        official.getModuleIdxFor? selector == official.getModuleIdx? selectorOwner &&
        official.getModuleIdxFor? name == official.getModuleIdx? owner &&
        source.getModuleIdxFor? witness == source.getModuleIdx? witnessOwner do
      throw <| IO.userError s!"unexpected skip agreement owner or universe for {name}"
    let find := Expr.fvar ⟨`patternSelector⟩
    let predicate := law.type.replace fun term => if term.isConstOf selector then some find else none
    let agreement := mkApp2 (mkConst ``Exists [.succ (.succ .zero)]) op.type
      (.lam `find op.type (predicate.abstract #[find]) .default)
    let expected := mkApp2 (mkConst ``Iff) agreement decision
    unless !predicate.equal law.type && (Kernel.check source {} expected).isOk &&
        Kernel.isDefEqGuarded source {} proof.type expected do
      throw <| IO.userError s!"incorrect original skip agreement for {name}"
    let kernel ← restoreEvidence source strict.toKernelEnv witness
    let root := portName witness
    let some (.thmInfo translated) := kernel.find? root | throw <| IO.userError s!"missing strict proof {root}"
    unless Kernel.isDefEqGuarded (Environment.ofKernelEnv kernel) {} translated.type (translate portName expected) do
      throw <| IO.userError s!"incorrect strict skip agreement for {name}"
    let count ← replayStrict kernel #[root]
    IO.println s!"Replayed {owner}/{name} with {selector} abstracted: {count} declarations, zero axioms."
    witnesses := witnesses.insert name witness
  return witnesses

public theorem forwardLongestIff :
    (type_of% @IsMatch.exists_isLongestMatch) ↔ (∀ P : Prop, P ∨ ¬ P) := by
  refine ⟨excludedMiddleOfLongest, ?_⟩
  intro em ρ pat model s pos
  induction pos using WellFounded.induction String.Slice.Pos.wellFounded_gt with
  | h pos ih =>
    intro matchPos
    cases em (∃ pos', pos < pos' ∧ IsMatch pat pos') with
    | inl later =>
      obtain ⟨pos', lt, hit⟩ := later
      exact ih _ lt hit
    | inr last => exact ⟨pos, matchPos, fun q lt hit => last ⟨q, lt, hit⟩⟩

public theorem backwardLongestIff :
    (type_of% @IsRevMatch.exists_isLongestRevMatch) ↔ (∀ P : Prop, P ∨ ¬ P) := by
  refine ⟨excludedMiddleOfRevLongest, ?_⟩
  intro em ρ pat model s pos
  induction pos using WellFounded.induction String.Slice.Pos.wellFounded_lt with
  | h pos ih =>
    intro matchPos
    cases em (∃ pos', pos' < pos ∧ IsRevMatch pat pos') with
    | inl earlier =>
      obtain ⟨pos', lt, hit⟩ := earlier
      exact ih _ lt hit
    | inr first => exact ⟨pos, matchPos, fun q lt hit => first ⟨q, lt, hit⟩⟩

public theorem matchesAtIffEM :
    (type_of% @matchesAt_iff_exists_isMatch) ↔ (∀ P : Prop, P ∨ ¬ P) := by
  refine ⟨excludedMiddleOfMatchesAt, ?_⟩
  intro em ρ pat _ s pos
  refine ⟨fun ⟨p, h⟩ => ⟨p, h.le, h.isLongestMatch_sliceFrom.isMatch⟩, fun ⟨p, hle, hit⟩ => ?_⟩
  obtain ⟨q, longest⟩ := (forwardLongestIff.mpr em) hit
  exact ⟨String.Slice.Pos.ofSliceFrom q, longest.isLongestMatchAt_ofSliceFrom⟩

public theorem revMatchesAtIffEM :
    (type_of% @revMatchesAt_iff_exists_isRevMatch) ↔ (∀ P : Prop, P ∨ ¬ P) := by
  refine ⟨excludedMiddleOfRevMatchesAt, ?_⟩
  intro em ρ pat _ s pos
  refine ⟨fun ⟨p, h⟩ => ⟨p, h.le, h.isLongestRevMatch_sliceTo.isRevMatch⟩, fun ⟨p, hle, hit⟩ => ?_⟩
  obtain ⟨q, longest⟩ := (backwardLongestIff.mpr em) hit
  exact ⟨String.Slice.Pos.ofSliceTo q, longest.isLongestRevMatchAt_ofSliceTo⟩

end OmegaChecks.InitInventory.StringPatterns
