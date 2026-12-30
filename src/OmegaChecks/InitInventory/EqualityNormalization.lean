module
public import Lean
import all Init.SimpLemmas
import all Init.Data.Nat.Basic

/-! Zero-axiom reductions of pinned Boolean, numeric and constructor equality rules. -/

public section
open Lean
namespace OmegaChecks.InitBoundaries
universe u v w

namespace OptionalIndex

/-- Equivalent decidable propositions are equal. -/
def DecidablePropExt : Prop :=
  ∀ {p q : Prop}, [Decidable p] → [Decidable q] → (p ↔ q) → p = q

theorem decidablePropExtOfIte (rule : type_of% @Lean.Grind.ite_true_false) : DecidablePropExt := by
  intro p q dp dq iff
  cases dp with
  | isTrue hp =>
    exact (@rule p (.isTrue hp)).symm.trans (@rule q (.isTrue (iff.mp hp)))
  | isFalse hn =>
    exact (@rule p (.isFalse hn)).symm.trans (@rule q (.isFalse (fun hq => hn (iff.mpr hq))))

private theorem represented (read : type_of% (@isSome_getElem?.{0,0,0}))
    (p : Prop) (d : Decidable p) : (@decide p d = true) = p := by
  let dom (_ _ : Unit) := p
  let answer := @ite (Option Unit) p d (some ()) none
  letI : GetElem? Unit Unit Unit dom := {
    getElem := fun _ _ _ => ()
    getElem? := fun _ _ => answer
    getElem! := fun {_} _ _ => answer.getD default }
  letI : LawfulGetElem Unit Unit Unit dom := {
    getElem?_def := by
      intro c i other
      cases d <;> cases other <;> first | rfl | contradiction
    getElem!_def := by intro inhabited c i; cases d <;> rfl }
  have h := @read Unit Unit Unit dom inferInstance inferInstance () () d
  cases d <;> exact h

theorem decidablePropExtOfIsSome (read : type_of% (@isSome_getElem?.{0,0,0})) :
    DecidablePropExt := by
  intro p q dp dq eqv
  refine (represented read p dp).symm.trans ((congrArg (fun b : Bool => b = true) ?_).trans (represented read q dq))
  cases dp with
  | isTrue hp => exact (decide_eq_true (eqv.mp hp)).symm
  | isFalse hp => exact (decide_eq_false (fun hq => hp (eqv.mpr hq))).symm

/-- Lawful lookup reflects a decidable domain, so decidable propositional
extensionality suffices to recover the pinned equality. -/
theorem isSomeOfDecidablePropExt (ext : DecidablePropExt) :
    type_of% (@isSome_getElem?.{u,v,w}) := by
  intro cont idx elem dom ge lawful c i d
  apply ext
  rw [getElem?_def]
  cases d with
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse h => exact ⟨fun eq => Bool.noConfusion eq, fun hp => (h hp).elim⟩

theorem isSomeIffDecidablePropExt :
    (type_of% (@isSome_getElem?.{0,0,0})) ↔ DecidablePropExt :=
  ⟨decidablePropExtOfIsSome, isSomeOfDecidablePropExt⟩

end OptionalIndex

namespace BooleanReflection

/-- The truth of a successful Boolean test, expressed as equality of propositions. -/
def TrueBit := (true = true) = True

/-- The falsity of an unsuccessful Boolean test, expressed as equality of propositions. -/
def FalseBit := (false = true) = False

/-- Simultaneously negating both sides preserves Boolean identity propositions. -/
def Mirror := ((false = false) = (true = true)) ∧ ((true = false) = (false = true))

theorem mirrorOfNotTrue (rule : type_of% @Bool.not_eq_true') : Mirror :=
  ⟨(rule false).symm, (rule true).symm⟩

theorem mirrorOfNotFalse (rule : type_of% @Bool.not_eq_false') : Mirror :=
  ⟨rule true, rule false⟩

theorem mirrorOfBEq (rule : type_of% @Bool.beq_to_eq) : Mirror :=
  ⟨(rule false false).symm, (rule true false).symm⟩

/-- The two Boolean proposition equalities suffice for all rows of each pinned rule. -/
theorem mirrorIffNotTrue : Mirror ↔ (type_of% @Bool.not_eq_true') :=
  ⟨fun h b => by cases b <;> first | exact h.1.symm | exact h.2.symm, mirrorOfNotTrue⟩

theorem mirrorIffNotFalse : Mirror ↔ (type_of% @Bool.not_eq_false') :=
  ⟨fun h b => by cases b <;> first | exact h.1 | exact h.2, mirrorOfNotFalse⟩

theorem mirrorIffBEq : Mirror ↔ (type_of% @Bool.beq_to_eq) :=
  ⟨fun h a b => by cases a <;> cases b <;> first | rfl | exact h.1.symm | exact h.2.symm,
    mirrorOfBEq⟩

private theorem matched {b : Bool} (h : b = true) : ((b = true) = True) ↔ TrueBit := by
  cases h
  exact Iff.rfl

/-- A successful lookup transports its reflection equation to the Boolean value true. -/
theorem successfulBitRead {b : Bool} (value : b = true) (law : (b = true) = True) : TrueBit :=
  (matched value).mp law

/-- Reading the single set bit compares its truth with a bound-witnessed truth. -/
def SingleBitBound := (true = true) = (∃ _ : 0 < 1, true = true)

theorem extractSingleBit {out source : Bool} (read : out = true) (original : source = true)
    (law : (out = true) = (∃ _ : 0 < 1, source = true)) : SingleBitBound := by
  cases read
  cases original
  exact law

theorem successfulBitIff : (type_of% @BitVec.getElem_of_getLsbD_eq_true) ↔ TrueBit := by
  constructor
  · intro rule
    exact successfulBitRead rfl (@rule 1 1#1 0 rfl)
  · intro tag w x i h
    exact (matched ((BitVec.getLsbD_eq_getElem (BitVec.lt_of_getLsbD h)).symm.trans h)).mpr tag

example (rule : type_of% @BitVec.getElem_extractLsb'_eq_decide_getElem) : SingleBitBound := by
  apply extractSingleBit (out := (BitVec.extractLsb' 0 1 1#1)[0]) (source := (1#1)[0])
  · rw [BitVec.getElem_extractLsb']
    rfl
  · rfl
  · exact @rule 1 0 1 1#1 0 (by decide)

/-- A bounded existential leaves a false bit false, and admits a true bit at every valid index. -/
def BoundedBitReflection : Prop :=
  (∀ i w : Nat, (false = true) = (∃ _ : i < w, false = true)) ∧
  (∀ i w : Nat, i < w → (true = true) = (∃ _ : i < w, true = true))

private theorem boundedBitAt (law : type_of% @BitVec.getElem_extractLsb'_eq_decide_getElem)
    (x : BitVec w) (i : Nat) :
    (x.getLsbD i = true) = (∃ _ : i < w, x.getLsbD i = true) := by
  have first := @law w i 1 x 0 (Nat.zero_lt_succ 0)
  rw [BitVec.getElem_extractLsb'] at first
  exact first

theorem extractIffBoundedBitReflection : (type_of% @BitVec.getElem_extractLsb'_eq_decide_getElem) ↔ BoundedBitReflection := by
  constructor
  · intro law
    constructor
    · intro i w
      have zero := boundedBitAt law (0#w) i
      rw [BitVec.getLsbD_zero] at zero
      exact zero
    · intro i w hi
      have one := boundedBitAt law (BitVec.allOnes w) i
      rw [BitVec.getLsbD_allOnes, decide_eq_true hi] at one
      exact one
  · rintro ⟨zero, one⟩ w start len x i hi
    rw [BitVec.getElem_extractLsb']
    change (x.getLsbD (start + i) = true) = (∃ _ : start + i < w, x.getLsbD (start + i) = true)
    cases bit : x.getLsbD (start + i) with
    | false => exact zero _ _
    | true => exact one _ _ (BitVec.lt_of_getLsbD bit)

private theorem mismatched {b : Bool} (h : ¬ b = true) : ((b = true) = False) ↔ FalseBit := by
  cases b with
  | false => exact Iff.rfl
  | true => exact (h rfl).elim

theorem int8LTTrue (rule : type_of% @Lean.Sym.Int8.lt_eq_true) : TrueBit :=
  (matched (show (0 : Int8) < 1 from by decide)).mp (rule (0 : Int8) 1 (by decide))

theorem int8LTFalse (rule : type_of% @Lean.Sym.Int8.lt_eq_false) : FalseBit :=
  (mismatched (show ¬ (0 : Int8) < 0 from by decide)).mp (rule (0 : Int8) 0 (by decide))

theorem int8LETrue (rule : type_of% @Lean.Sym.Int8.le_eq_true) : TrueBit :=
  (matched (show (0 : Int8) ≤ 0 from by decide)).mp (rule (0 : Int8) 0 (by decide))

theorem int8LEFalse (rule : type_of% @Lean.Sym.Int8.le_eq_false) : FalseBit :=
  (mismatched (show ¬ (1 : Int8) ≤ 0 from by decide)).mp (rule (1 : Int8) 0 (by decide))

theorem int16LTTrue (rule : type_of% @Lean.Sym.Int16.lt_eq_true) : TrueBit :=
  (matched (show (0 : Int16) < 1 from by decide)).mp (rule (0 : Int16) 1 (by decide))

theorem int16LTFalse (rule : type_of% @Lean.Sym.Int16.lt_eq_false) : FalseBit :=
  (mismatched (show ¬ (0 : Int16) < 0 from by decide)).mp (rule (0 : Int16) 0 (by decide))

theorem int16LETrue (rule : type_of% @Lean.Sym.Int16.le_eq_true) : TrueBit :=
  (matched (show (0 : Int16) ≤ 0 from by decide)).mp (rule (0 : Int16) 0 (by decide))

theorem int16LEFalse (rule : type_of% @Lean.Sym.Int16.le_eq_false) : FalseBit :=
  (mismatched (show ¬ (1 : Int16) ≤ 0 from by decide)).mp (rule (1 : Int16) 0 (by decide))

theorem int32LTTrue (rule : type_of% @Lean.Sym.Int32.lt_eq_true) : TrueBit :=
  (matched (show (0 : Int32) < 1 from by decide)).mp (rule (0 : Int32) 1 (by decide))

theorem int32LTFalse (rule : type_of% @Lean.Sym.Int32.lt_eq_false) : FalseBit :=
  (mismatched (show ¬ (0 : Int32) < 0 from by decide)).mp (rule (0 : Int32) 0 (by decide))

theorem int32LETrue (rule : type_of% @Lean.Sym.Int32.le_eq_true) : TrueBit :=
  (matched (show (0 : Int32) ≤ 0 from by decide)).mp (rule (0 : Int32) 0 (by decide))

theorem int32LEFalse (rule : type_of% @Lean.Sym.Int32.le_eq_false) : FalseBit :=
  (mismatched (show ¬ (1 : Int32) ≤ 0 from by decide)).mp (rule (1 : Int32) 0 (by decide))

theorem int64LTTrue (rule : type_of% @Lean.Sym.Int64.lt_eq_true) : TrueBit :=
  (matched (show (0 : Int64) < 1 from by decide)).mp (rule (0 : Int64) 1 (by decide))

theorem int64LTFalse (rule : type_of% @Lean.Sym.Int64.lt_eq_false) : FalseBit :=
  (mismatched (show ¬ (0 : Int64) < 0 from by decide)).mp (rule (0 : Int64) 0 (by decide))

theorem int64LETrue (rule : type_of% @Lean.Sym.Int64.le_eq_true) : TrueBit :=
  (matched (show (0 : Int64) ≤ 0 from by decide)).mp (rule (0 : Int64) 0 (by decide))

theorem int64LEFalse (rule : type_of% @Lean.Sym.Int64.le_eq_false) : FalseBit :=
  (mismatched (show ¬ (1 : Int64) ≤ 0 from by decide)).mp (rule (1 : Int64) 0 (by decide))

private def ratZero : Rat := ⟨0, 1, by decide, rfl⟩
private def ratOne : Rat := ⟨1, 1, by decide, rfl⟩

theorem ratLTTrue (rule : type_of% @Lean.Sym.Rat.lt_eq_true) : TrueBit :=
  (matched (show ratZero < ratOne from by decide)).mp (rule ratZero ratOne (by decide))

theorem ratLTFalse (rule : type_of% @Lean.Sym.Rat.lt_eq_false) : FalseBit :=
  (mismatched (show ¬ ratZero < ratZero from by decide)).mp (rule ratZero ratZero (by decide))

/-- The rational non-strict order tests whether the reverse comparison is false. -/
def FalseEqualsFalse := (false = false) = True

def TrueEqualsFalse := (true = false) = False

theorem ratLETrue (rule : type_of% @Lean.Sym.Rat.le_eq_true) : FalseEqualsFalse :=
  rule ratZero ratZero (by decide)

theorem ratLEFalse (rule : type_of% @Lean.Sym.Rat.le_eq_false) : TrueEqualsFalse :=
  rule ratOne ratZero (by decide)

/-- A single Boolean tag constructs every original signed-word comparison of this polarity
and the corresponding strict rational comparison, at every input. -/
theorem trueComparisons : TrueBit ↔
    (type_of% @Lean.Sym.Int8.lt_eq_true) ∧ (type_of% @Lean.Sym.Int8.le_eq_true) ∧
    (type_of% @Lean.Sym.Int16.lt_eq_true) ∧ (type_of% @Lean.Sym.Int16.le_eq_true) ∧
    (type_of% @Lean.Sym.Int32.lt_eq_true) ∧ (type_of% @Lean.Sym.Int32.le_eq_true) ∧
    (type_of% @Lean.Sym.Int64.lt_eq_true) ∧ (type_of% @Lean.Sym.Int64.le_eq_true) ∧
    (type_of% @Lean.Sym.Rat.lt_eq_true) := by
  constructor
  · intro tag
    repeat' apply And.intro
    all_goals exact fun _ _ h => (matched (of_decide_eq_true h)).mpr tag
  · intro rules
    exact int8LTTrue rules.1

/-- A single Boolean tag constructs every original signed-word comparison of this polarity
and the corresponding strict rational comparison, at every input. -/
theorem falseComparisons : FalseBit ↔
    (type_of% @Lean.Sym.Int8.lt_eq_false) ∧ (type_of% @Lean.Sym.Int8.le_eq_false) ∧
    (type_of% @Lean.Sym.Int16.lt_eq_false) ∧ (type_of% @Lean.Sym.Int16.le_eq_false) ∧
    (type_of% @Lean.Sym.Int32.lt_eq_false) ∧ (type_of% @Lean.Sym.Int32.le_eq_false) ∧
    (type_of% @Lean.Sym.Int64.lt_eq_false) ∧ (type_of% @Lean.Sym.Int64.le_eq_false) ∧
    (type_of% @Lean.Sym.Rat.lt_eq_false) := by
  constructor
  · intro tag
    repeat' apply And.intro
    all_goals exact fun _ _ h => (mismatched (of_decide_eq_false h)).mpr tag
  · intro rules
    exact int8LTFalse rules.1

theorem ratLETrueIff : (type_of% @Lean.Sym.Rat.le_eq_true) ↔ FalseEqualsFalse := by
  refine ⟨ratLETrue, fun tag a b h => ?_⟩
  have yes : b.blt a = false := of_decide_eq_true h
  change (b.blt a = false) = True
  rw [yes]
  exact tag

theorem ratLEFalseIff : (type_of% @Lean.Sym.Rat.le_eq_false) ↔ TrueEqualsFalse := by
  refine ⟨ratLEFalse, fun tag a b h => ?_⟩
  have no : ¬b.blt a = false := of_decide_eq_false h
  change (b.blt a = false) = False
  cases e : b.blt a with
  | false => exact (no e).elim
  | true => exact tag

theorem decidablePropExtOfReflection (rule : type_of% @decide_eq_true_eq)
    : OptionalIndex.DecidablePropExt := by
  intro p q dp dq equiv
  have agree : decide p = decide q := by
    cases dp with
    | isTrue hp => exact (decide_eq_true (equiv.mp hp)).symm
    | isFalse hn => exact (decide_eq_false (fun hq => hn (equiv.mpr hq))).symm
  exact (rule (p := p)).symm.trans ((congrArg (fun b : Bool => b = true) agree).trans (rule (p := q)))

/-- Swapping distinct Boolean constructors preserves the proposition expressing their equality. -/
def Swapped : Prop := (true = false) = (false = true)

theorem ofEqSelf (rule : type_of% @eq_self.{1}) : TrueBit := @rule Bool true

theorem ofBooleanDecision (rule : type_of% @Lean.Sym.Bool.eq_eq_true) : TrueBit :=
  rule true true rfl

theorem ofNegativeDecision (rule : type_of% @Lean.Sym.Bool.eq_eq_false) : FalseBit :=
  rule false true rfl

/-- The two equal pairs exhaust successful Boolean equality tests. -/
theorem positiveBooleanIff : (type_of% @Lean.Sym.Bool.eq_eq_true) ↔ TrueBit ∧ FalseEqualsFalse := by
  constructor
  · intro rule
    exact ⟨rule true true rfl, rule false false rfl⟩
  · rintro ⟨tt, ff⟩ a b h
    cases a <;> cases b <;> first | exact ff | exact tt | cases h

/-- Both orientations of the unequal pair occur among the failed tests. -/
theorem negativeBooleanIff : (type_of% @Lean.Sym.Bool.eq_eq_false) ↔ FalseBit ∧ TrueEqualsFalse := by
  constructor
  · intro rule
    exact ⟨rule false true rfl, rule true false rfl⟩
  · rintro ⟨ft, tf⟩ a b h
    cases a <;> cases b <;> first | exact ft | exact tf | cases h

theorem swappedOfFalseLeft (rule : type_of% @Bool.false_eq) : Swapped := (rule true).symm

theorem swappedOfTrueLeft (rule : type_of% @Bool.true_eq) : Swapped := rule false

/-- The only non-reflexive branch of either swapping rule is the same closed equation. -/
theorem swappingRules : Swapped ↔ (type_of% @Bool.false_eq) ∧ (type_of% @Bool.true_eq) := by
  constructor
  · intro swap
    exact ⟨fun | false => rfl | true => swap.symm, fun | false => swap | true => rfl⟩
  · exact fun rules => swappedOfTrueLeft rules.2

run_cmd
  let env ← getEnv
  for name in [``TrueBit, ``FalseBit, ``Swapped, ``SingleBitBound] do
    let some (.defnInfo closed) := env.find? name | throwError "missing Boolean equation {name}"
    let some (_, lhs, rhs) := closed.value.eq? | throwError "{name} must be an equality"
    if Kernel.isDefEqGuarded env {} lhs rhs then
      throwError "the closed propositions in {name} must be definitionally distinct"

def bitReadEquivalences : List (Name × Name × Name) := [
  (``BitVec.getElem_of_getLsbD_eq_true, ``TrueBit, ``successfulBitIff),
  (``BitVec.getElem_extractLsb'_eq_decide_getElem, ``BoundedBitReflection, ``extractIffBoundedBitReflection)]

def witnesses : List (Name × (Name × Name)) := [
  (``eq_self, ``TrueBit, ``ofEqSelf),
  (``Lean.Sym.Bool.eq_eq_true, ``TrueBit, ``ofBooleanDecision),
  (``Lean.Sym.Bool.eq_eq_false, ``FalseBit, ``ofNegativeDecision),
  (``Bool.false_eq, ``Swapped, ``swappedOfFalseLeft),
  (``Bool.true_eq, ``Swapped, ``swappedOfTrueLeft),
  (``Lean.Sym.Int8.lt_eq_true, ``TrueBit, ``int8LTTrue),
  (``Lean.Sym.Int8.lt_eq_false, ``FalseBit, ``int8LTFalse),
  (``Lean.Sym.Int8.le_eq_true, ``TrueBit, ``int8LETrue),
  (``Lean.Sym.Int8.le_eq_false, ``FalseBit, ``int8LEFalse),
  (``Lean.Sym.Int16.lt_eq_true, ``TrueBit, ``int16LTTrue),
  (``Lean.Sym.Int16.lt_eq_false, ``FalseBit, ``int16LTFalse),
  (``Lean.Sym.Int16.le_eq_true, ``TrueBit, ``int16LETrue),
  (``Lean.Sym.Int16.le_eq_false, ``FalseBit, ``int16LEFalse),
  (``Lean.Sym.Int32.lt_eq_true, ``TrueBit, ``int32LTTrue),
  (``Lean.Sym.Int32.lt_eq_false, ``FalseBit, ``int32LTFalse),
  (``Lean.Sym.Int32.le_eq_true, ``TrueBit, ``int32LETrue),
  (``Lean.Sym.Int32.le_eq_false, ``FalseBit, ``int32LEFalse),
  (``Lean.Sym.Int64.lt_eq_true, ``TrueBit, ``int64LTTrue),
  (``Lean.Sym.Int64.lt_eq_false, ``FalseBit, ``int64LTFalse),
  (``Lean.Sym.Int64.le_eq_true, ``TrueBit, ``int64LETrue),
  (``Lean.Sym.Int64.le_eq_false, ``FalseBit, ``int64LEFalse),
  (``Lean.Sym.Rat.lt_eq_true, ``TrueBit, ``ratLTTrue),
  (``Lean.Sym.Rat.lt_eq_false, ``FalseBit, ``ratLTFalse),
  (``Lean.Sym.Rat.le_eq_true, ``FalseEqualsFalse, ``ratLETrue),
  (``Lean.Sym.Rat.le_eq_false, ``TrueEqualsFalse, ``ratLEFalse),
  (``Bool.not_eq_true', ``Mirror, ``mirrorOfNotTrue),
  (``Bool.not_eq_false', ``Mirror, ``mirrorOfNotFalse),
  (``Bool.beq_to_eq, ``Mirror, ``mirrorOfBEq),
  (``decide_eq_true_eq, ``OptionalIndex.DecidablePropExt, ``decidablePropExtOfReflection)]

end BooleanReflection

namespace StringComparison

/-- Reflect either the positive or the negative answer for a decidable relation. -/
def Reflection {α : Type} (r : α → α → Prop) [DecidableRel r] (answer : Bool) : Prop :=
  ∀ a b, decide (r a b) = answer → r a b = (if answer then True else False)

private theorem readback {α β : Type} (r : β → β → Prop) [DecidableRel r]
    (decode : α → β) (encode : β → α) (roundtrip : ∀ xs, decode (encode xs) = xs)
    (answer : Bool) : Reflection (fun a b => r (decode a) (decode b)) answer ↔ Reflection r answer := by
  constructor
  · intro onSource xs ys obs
    have test : decide (r (decode (encode xs)) (decode (encode ys))) = answer := by
      rwa [roundtrip, roundtrip]
    have rule := onSource (encode xs) (encode ys) test
    change r (decode (encode xs)) (decode (encode ys)) = _ at rule
    rwa [roundtrip, roundtrip] at rule
  · intro onList a b obs
    exact onList (decode a) (decode b) obs

/-- The strict comparison of strings uses the lexicographic order on their characters. -/
def StrictTrue := Reflection (fun a b : List Char => a < b) true
def StrictFalse := Reflection (fun a b : List Char => a < b) false

/-- Non-strict string comparison negates the strict comparison in the opposite direction. -/
def NonStrictTrue := Reflection (fun a b : List Char => ¬ b < a) true
def NonStrictFalse := Reflection (fun a b : List Char => ¬ b < a) false

theorem ltTrue : (type_of% @Lean.Sym.String.lt_eq_true) ↔ StrictTrue :=
  readback (fun a b : List Char => a < b) String.toList String.ofList
    (fun _ => String.toList_ofList) true

theorem ltFalse : (type_of% @Lean.Sym.String.lt_eq_false) ↔ StrictFalse :=
  readback (fun a b : List Char => a < b) String.toList String.ofList
    (fun _ => String.toList_ofList) false

theorem leTrue : (type_of% @Lean.Sym.String.le_eq_true) ↔ NonStrictTrue :=
  readback (fun a b : List Char => ¬ b < a) String.toList String.ofList
    (fun _ => String.toList_ofList) true

theorem leFalse : (type_of% @Lean.Sym.String.le_eq_false) ↔ NonStrictFalse :=
  readback (fun a b : List Char => ¬ b < a) String.toList String.ofList
    (fun _ => String.toList_ofList) false

def equivalences : List (Name × Name × Name) := [
  (``Lean.Sym.String.lt_eq_true, ``StrictTrue, ``ltTrue),
  (``Lean.Sym.String.lt_eq_false, ``StrictFalse, ``ltFalse),
  (``Lean.Sym.String.le_eq_true, ``NonStrictTrue, ``leTrue),
  (``Lean.Sym.String.le_eq_false, ``NonStrictFalse, ``leFalse)]

end StringComparison

namespace SymbolicComparison


/-- The relation has the same proposition on equivalent observations and identifies
one successful observation with True and one unsuccessful observation with False. -/
def Boundary {ι : Type u} (r : ι → Prop) (pos neg : ι) : Prop :=
  (∀ i j, (r i ↔ r j) → r i = r j) ∧ r pos = True ∧ r neg = False

private def Pos {ι : Type u} (r : ι → Prop) [DecidablePred r] : Prop :=
  ∀ i, decide (r i) = true → r i = True

private def Neg {ι : Type u} (r : ι → Prop) [DecidablePred r] : Prop :=
  ∀ i, decide (r i) = false → r i = False

private theorem boundaryIff {ι : Type u} (r : ι → Prop) [DecidablePred r] (pos neg : ι)
    (hp : r pos) (hn : ¬r neg) : Pos r ∧ Neg r ↔ Boundary r pos neg := by
  constructor
  · rintro ⟨yes, no⟩
    refine ⟨?_, yes pos (decide_eq_true hp), no neg (decide_eq_false hn)⟩
    intro i j eqv
    cases d : decide (r i) with
    | false => exact (no i d).trans (no j (decide_eq_false (fun h => of_decide_eq_false d (eqv.mpr h)))).symm
    | true => exact (yes i d).trans (yes j (decide_eq_true (eqv.mp (of_decide_eq_true d)))).symm
  · rintro ⟨cohere, yes, no⟩
    constructor
    · intro i h
      exact (cohere i pos ⟨fun _ => hp, fun _ => of_decide_eq_true h⟩).trans yes
    · intro i h
      exact (cohere i neg ⟨fun hi => (of_decide_eq_false h hi).elim, fun hn' => (hn hn').elim⟩).trans no

theorem binary {α : Type u} (r : α → α → Prop) [DecidableRel r] (x y z w : α)
    (hp : r x y) (hn : ¬r z w) :
    ((∀ a b, decide (r a b) = true → r a b = True) ∧
     (∀ a b, decide (r a b) = false → r a b = False)) ↔
    Boundary (fun t : α × α => r t.1 t.2) (x,y) (z,w) := by
  apply Iff.trans _ (boundaryIff (fun t : α × α => r t.1 t.2) (x,y) (z,w) hp hn)
  exact ⟨fun ⟨yes, no⟩ => ⟨fun (a,b) => yes a b, fun (a,b) => no a b⟩,
         fun ⟨yes, no⟩ => ⟨fun a b => yes (a,b), fun a b => no (a,b)⟩⟩

/-- Observations at distinct widths can be compared whenever both have the same truth value. -/
theorem indexed {α : Nat → Type u} (r : {n : Nat} → α n → α n → Prop)
    [d : ∀ n, DecidableRel (@r n)] (x y z w : α 2) (hp : r x y) (hn : ¬r z w) :
    ((∀ {n} (a b : α n), decide (r a b) = true → r a b = True) ∧
     (∀ {n} (a b : α n), decide (r a b) = false → r a b = False)) ↔
    Boundary (fun t : (Σ n, α n × α n) => r t.2.1 t.2.2) ⟨2,x,y⟩ ⟨2,z,w⟩ := by
  let obs := fun t : (Σ n, α n × α n) => r t.2.1 t.2.2
  letI : DecidablePred obs := fun t => d t.1 t.2.1 t.2.2
  apply Iff.trans _ (boundaryIff obs _ _ hp hn)
  constructor
  · rintro ⟨yes,no⟩
    exact ⟨fun ⟨_,a,b⟩ => yes a b, fun ⟨_,a,b⟩ => no a b⟩
  · rintro ⟨yes,no⟩
    exact ⟨fun {n} a b => yes ⟨n,a,b⟩, fun {n} a b => no ⟨n,a,b⟩⟩

/-- For equality, the whole positive rule reduces further to its diagonal by equality elimination. -/
def Diagonal (α : Type u) : Prop := ∀ a : α, (a = a) = True

theorem eqTrueIffDiagonal (α : Type u) [DecidableEq α] :
    (∀ a b : α, decide (a = b) = true → (a = b) = True) ↔ Diagonal α := by
  constructor
  · exact fun rule a => rule a a (decide_eq_true rfl)
  · intro diagonal a b h
    cases of_decide_eq_true h
    exact diagonal a

abbrev ratZero : Rat := ⟨0, 1, by decide, rfl⟩

abbrev ratOne : Rat := ⟨1, 1, by decide, rfl⟩

abbrev finZero : Fin 2 := ⟨0, by decide⟩

abbrev finOne : Fin 2 := ⟨1, by decide⟩

local macro "compare_type " rule:ident yes:ident no:ident carrier:term:arg rel:term:arg
    pos₁:term:arg pos₂:term:arg neg₁:term:arg neg₂:term:arg : command =>
  `(theorem $rule : (type_of% @$yes) ∧ (type_of% @$no) ↔
      Boundary (fun t : $carrier × $carrier => ($rel) t.1 t.2) ($pos₁,$pos₂) ($neg₁,$neg₂) :=
    binary ($rel) $pos₁ $pos₂ $neg₁ $neg₂ (by decide) (by decide))

local macro "compare_width " rule:ident yes:ident no:ident carrier:term:arg rel:term:arg
    pos₁:term:arg pos₂:term:arg neg₁:term:arg neg₂:term:arg : command =>
  `(theorem $rule : (type_of% @$yes) ∧ (type_of% @$no) ↔
      Boundary (fun t : (Σ n, $carrier n × $carrier n) => ($rel) t.2.1 t.2.2)
        ⟨2, $pos₁, $pos₂⟩ ⟨2, $neg₁, $neg₂⟩ :=
    indexed (α := $carrier) (fun {n} (a b : $carrier n) => ($rel) a b)
      $pos₁ $pos₂ $neg₁ $neg₂ (by decide) (by decide))

compare_type natLt Lean.Sym.Nat.lt_eq_true Lean.Sym.Nat.lt_eq_false Nat (· < ·) 0 1 1 0
compare_type intLt Lean.Sym.Int.lt_eq_true Lean.Sym.Int.lt_eq_false Int (· < ·) 0 1 1 0
compare_type ratLt Lean.Sym.Rat.lt_eq_true Lean.Sym.Rat.lt_eq_false Rat (· < ·) ratZero ratOne ratOne ratZero
compare_type int8Lt Lean.Sym.Int8.lt_eq_true Lean.Sym.Int8.lt_eq_false Int8 (· < ·) 0 1 1 0
compare_type int16Lt Lean.Sym.Int16.lt_eq_true Lean.Sym.Int16.lt_eq_false Int16 (· < ·) 0 1 1 0
compare_type int32Lt Lean.Sym.Int32.lt_eq_true Lean.Sym.Int32.lt_eq_false Int32 (· < ·) 0 1 1 0
compare_type int64Lt Lean.Sym.Int64.lt_eq_true Lean.Sym.Int64.lt_eq_false Int64 (· < ·) 0 1 1 0
compare_type uInt8Lt Lean.Sym.UInt8.lt_eq_true Lean.Sym.UInt8.lt_eq_false UInt8 (· < ·) 0 1 1 0
compare_type uInt16Lt Lean.Sym.UInt16.lt_eq_true Lean.Sym.UInt16.lt_eq_false UInt16 (· < ·) 0 1 1 0
compare_type uInt32Lt Lean.Sym.UInt32.lt_eq_true Lean.Sym.UInt32.lt_eq_false UInt32 (· < ·) 0 1 1 0
compare_type uInt64Lt Lean.Sym.UInt64.lt_eq_true Lean.Sym.UInt64.lt_eq_false UInt64 (· < ·) 0 1 1 0
compare_width finLt Lean.Sym.Fin.lt_eq_true Lean.Sym.Fin.lt_eq_false Fin (· < ·) finZero finOne finOne finZero
compare_width bitVecLt Lean.Sym.BitVec.lt_eq_true Lean.Sym.BitVec.lt_eq_false BitVec (· < ·) 0 1 1 0
compare_type charLt Lean.Sym.Char.lt_eq_true Lean.Sym.Char.lt_eq_false Char (· < ·) 'a' 'b' 'b' 'a'
compare_type natLe Lean.Sym.Nat.le_eq_true Lean.Sym.Nat.le_eq_false Nat (· ≤ ·) 0 1 1 0
compare_type intLe Lean.Sym.Int.le_eq_true Lean.Sym.Int.le_eq_false Int (· ≤ ·) 0 1 1 0
compare_type ratLe Lean.Sym.Rat.le_eq_true Lean.Sym.Rat.le_eq_false Rat (· ≤ ·) ratZero ratOne ratOne ratZero
compare_type int8Le Lean.Sym.Int8.le_eq_true Lean.Sym.Int8.le_eq_false Int8 (· ≤ ·) 0 1 1 0
compare_type int16Le Lean.Sym.Int16.le_eq_true Lean.Sym.Int16.le_eq_false Int16 (· ≤ ·) 0 1 1 0
compare_type int32Le Lean.Sym.Int32.le_eq_true Lean.Sym.Int32.le_eq_false Int32 (· ≤ ·) 0 1 1 0
compare_type int64Le Lean.Sym.Int64.le_eq_true Lean.Sym.Int64.le_eq_false Int64 (· ≤ ·) 0 1 1 0
compare_type uInt8Le Lean.Sym.UInt8.le_eq_true Lean.Sym.UInt8.le_eq_false UInt8 (· ≤ ·) 0 1 1 0
compare_type uInt16Le Lean.Sym.UInt16.le_eq_true Lean.Sym.UInt16.le_eq_false UInt16 (· ≤ ·) 0 1 1 0
compare_type uInt32Le Lean.Sym.UInt32.le_eq_true Lean.Sym.UInt32.le_eq_false UInt32 (· ≤ ·) 0 1 1 0
compare_type uInt64Le Lean.Sym.UInt64.le_eq_true Lean.Sym.UInt64.le_eq_false UInt64 (· ≤ ·) 0 1 1 0
compare_width finLe Lean.Sym.Fin.le_eq_true Lean.Sym.Fin.le_eq_false Fin (· ≤ ·) finZero finOne finOne finZero
compare_width bitVecLe Lean.Sym.BitVec.le_eq_true Lean.Sym.BitVec.le_eq_false BitVec (· ≤ ·) 0 1 1 0
compare_type charLe Lean.Sym.Char.le_eq_true Lean.Sym.Char.le_eq_false Char (· ≤ ·) 'a' 'b' 'b' 'a'
compare_type boolEq Lean.Sym.Bool.eq_eq_true Lean.Sym.Bool.eq_eq_false Bool (· = ·) false false false true
compare_type natEq Lean.Sym.Nat.eq_eq_true Lean.Sym.Nat.eq_eq_false Nat (· = ·) 0 0 0 1
compare_type intEq Lean.Sym.Int.eq_eq_true Lean.Sym.Int.eq_eq_false Int (· = ·) 0 0 0 1
compare_type ratEq Lean.Sym.Rat.eq_eq_true Lean.Sym.Rat.eq_eq_false Rat (· = ·) ratZero ratZero ratZero ratOne
compare_type int8Eq Lean.Sym.Int8.eq_eq_true Lean.Sym.Int8.eq_eq_false Int8 (· = ·) 0 0 0 1
compare_type int16Eq Lean.Sym.Int16.eq_eq_true Lean.Sym.Int16.eq_eq_false Int16 (· = ·) 0 0 0 1
compare_type int32Eq Lean.Sym.Int32.eq_eq_true Lean.Sym.Int32.eq_eq_false Int32 (· = ·) 0 0 0 1
compare_type int64Eq Lean.Sym.Int64.eq_eq_true Lean.Sym.Int64.eq_eq_false Int64 (· = ·) 0 0 0 1
compare_type uInt8Eq Lean.Sym.UInt8.eq_eq_true Lean.Sym.UInt8.eq_eq_false UInt8 (· = ·) 0 0 0 1
compare_type uInt16Eq Lean.Sym.UInt16.eq_eq_true Lean.Sym.UInt16.eq_eq_false UInt16 (· = ·) 0 0 0 1
compare_type uInt32Eq Lean.Sym.UInt32.eq_eq_true Lean.Sym.UInt32.eq_eq_false UInt32 (· = ·) 0 0 0 1
compare_type uInt64Eq Lean.Sym.UInt64.eq_eq_true Lean.Sym.UInt64.eq_eq_false UInt64 (· = ·) 0 0 0 1
compare_width finEq Lean.Sym.Fin.eq_eq_true Lean.Sym.Fin.eq_eq_false Fin (· = ·) finZero finZero finZero finOne
compare_width bitVecEq Lean.Sym.BitVec.eq_eq_true Lean.Sym.BitVec.eq_eq_false BitVec (· = ·) 0 0 0 1
theorem stringEq (x y : String) (h : x ≠ y) :
    (type_of% @Lean.Sym.String.eq_eq_true) ∧ (type_of% @Lean.Sym.String.eq_eq_false) ↔
      Boundary (fun t : String × String => t.1 = t.2) (x,x) (x,y) :=
  binary (· = ·) x x x y rfl h
compare_type charEq Lean.Sym.Char.eq_eq_true Lean.Sym.Char.eq_eq_false Char (· = ·) 'a' 'a' 'a' 'b'


/-- Abstract the decision procedure. Specializing this type at the pinned
decision yields the two original divisibility rules, in their original order. -/
abbrev DecisionRules {α : Type u} (r : α → α → Prop) (d : DecidableRel r) :=
  (∀ a b, @decide (r a b) (d a b) = true → r a b = True) ∧
  (∀ a b, @decide (r a b) (d a b) = false → r a b = False)

theorem natDvd (d : DecidableRel fun a b : Nat => a ∣ b) :
    DecisionRules (fun a b : Nat => a ∣ b) d ↔
    Boundary (fun t : Nat × Nat => t.1 ∣ t.2) (1,0) (0,1) :=
  @binary Nat (fun a b => a ∣ b) d 1 0 0 1 ⟨0, rfl⟩ (fun ⟨_, h⟩ => Nat.noConfusion (h.trans (Nat.zero_mul _)))

theorem intDvd (d : DecidableRel fun a b : Int => a ∣ b) :
    DecisionRules (fun a b : Int => a ∣ b) d ↔
    Boundary (fun t : Int × Int => t.1 ∣ t.2) (1,0) (0,1) :=
  @binary Int (fun a b => a ∣ b) d 1 0 0 1 ⟨0, rfl⟩ (by
    rintro ⟨k, h⟩
    have zero : (0 : Int) * k = 0 := by
      cases k with
      | ofNat n => exact congrArg Int.ofNat (Nat.zero_mul n)
      | negSucc n => exact congrArg Int.negOfNat (Nat.zero_mul (n + 1))
    exact Int.one_ne_zero (h.trans zero))

example : ((type_of% @Lean.Sym.Nat.dvd_eq_true) ∧ (type_of% @Lean.Sym.Nat.dvd_eq_false)) =
    DecisionRules (fun a b : Nat => a ∣ b) inferInstance := rfl
example : ((type_of% @Lean.Sym.Int.dvd_eq_true) ∧ (type_of% @Lean.Sym.Int.dvd_eq_false)) =
    DecisionRules (fun a b : Int => a ∣ b) inferInstance := rfl

theorem orTrueIff : (type_of% @Lean.Sym.or_eq_true_left) ↔ (type_of% @true_or) := by
  constructor
  · exact fun rule b => rule True b rfl
  · intro base a b h
    cases h
    exact base b

theorem orFalseIff : (type_of% @Lean.Sym.or_eq_right) ↔ (type_of% @false_or) := by
  constructor
  · exact fun rule b => rule False b rfl
  · intro base a b h
    cases h
    exact base b

theorem andFalseIff : (type_of% @Lean.Sym.and_eq_false_left) ↔ (type_of% @false_and) := by
  constructor
  · exact fun rule b => rule False b rfl
  · intro base a b h
    cases h
    exact base b

theorem andTrueIff : (type_of% @Lean.Sym.and_eq_left) ↔ (type_of% @true_and) := by
  constructor
  · exact fun rule b => rule True b rfl
  · intro base a b h
    cases h
    exact base b

theorem notFalseIff : (type_of% @Lean.Sym.not_false_eq) ↔ (type_of% @not_false_eq_true) := Iff.rfl
theorem notTrueIff : (type_of% @Lean.Sym.not_true_eq) ↔ (type_of% @not_true_eq_false) := Iff.rfl

theorem neSelfIff (positive : type_of% @eq_self.{u}) :
    (type_of% @Lean.Sym.ne_self.{u}) ↔ (type_of% @not_true_eq_false) := by
  constructor
  · intro rule
    let a := PUnit.unit.{u}
    exact (congrArg Not (positive a)).symm.trans (rule a)
  · exact fun zero {α} a => (congrArg Not (positive a)).trans zero

/-- Original-type equivalences and their proof roots for empty-kernel replay. -/
def witnesses : List Name := [
  ``natLt, ``intLt, ``ratLt, ``int8Lt, ``int16Lt,
  ``int32Lt, ``int64Lt, ``uInt8Lt, ``uInt16Lt, ``uInt32Lt,
  ``uInt64Lt, ``finLt, ``bitVecLt, ``charLt, ``natLe,
  ``intLe, ``ratLe, ``int8Le, ``int16Le, ``int32Le,
  ``int64Le, ``uInt8Le, ``uInt16Le, ``uInt32Le, ``uInt64Le,
  ``finLe, ``bitVecLe, ``charLe, ``boolEq, ``natEq,
  ``intEq, ``ratEq, ``int8Eq, ``int16Eq, ``int32Eq,
  ``int64Eq, ``uInt8Eq, ``uInt16Eq, ``uInt32Eq, ``uInt64Eq,
  ``finEq, ``bitVecEq, ``stringEq, ``charEq, ``eqTrueIffDiagonal,
  ``natDvd, ``intDvd, ``orTrueIff, ``orFalseIff, ``andFalseIff,
  ``andTrueIff, ``notFalseIff, ``notTrueIff, ``neSelfIff]

end SymbolicComparison

namespace NaturalComparison

/-- Every pair of naturals fits in one finite type. Its cardinality remains arbitrary
in the symbolic rule for `Fin`. -/
private theorem onFin (P : Nat → Nat → Prop) :
    (∀ {n} (a b : Fin n), P a.val b.val) ↔ ∀ a b, P a b :=
  ⟨fun rule a b => @rule (a+b+1) ⟨a, Nat.lt_succ_of_le (Nat.le_add_right a b)⟩
    ⟨b, Nat.lt_succ_of_le (Nat.le_add_left b a)⟩, fun rule _ a b => rule a.val b.val⟩

private theorem onWords (P : Nat → Nat → Prop) :
    (∀ {n} (a b : BitVec n), P a.toNat b.toNat) ↔ ∀ a b, P a b :=
  ⟨fun rule a b => @rule (a+b)
    (.ofFin ⟨a, Nat.lt_of_le_of_lt (Nat.le_add_right a b) Nat.lt_two_pow_self⟩)
    (.ofFin ⟨b, Nat.lt_of_le_of_lt (Nat.le_add_left b a) Nat.lt_two_pow_self⟩),
   fun rule _ a b => rule a.toNat b.toNat⟩

theorem finLTTrue : (type_of% @Lean.Sym.Fin.lt_eq_true) ↔ (type_of% @Lean.Sym.Nat.lt_eq_true) :=
  onFin fun a b => decide (a < b) = true → (a < b) = True

theorem finLTFalse : (type_of% @Lean.Sym.Fin.lt_eq_false) ↔ (type_of% @Lean.Sym.Nat.lt_eq_false) :=
  onFin fun a b => decide (a < b) = false → (a < b) = False

theorem finLETrue : (type_of% @Lean.Sym.Fin.le_eq_true) ↔ (type_of% @Lean.Sym.Nat.le_eq_true) :=
  onFin fun a b => decide (a ≤ b) = true → (a ≤ b) = True

theorem finLEFalse : (type_of% @Lean.Sym.Fin.le_eq_false) ↔ (type_of% @Lean.Sym.Nat.le_eq_false) :=
  onFin fun a b => decide (a ≤ b) = false → (a ≤ b) = False

theorem bitVecLTTrue : (type_of% @Lean.Sym.BitVec.lt_eq_true) ↔ (type_of% @Lean.Sym.Nat.lt_eq_true) :=
  onWords fun a b => decide (a < b) = true → (a < b) = True

theorem bitVecLTFalse : (type_of% @Lean.Sym.BitVec.lt_eq_false) ↔ (type_of% @Lean.Sym.Nat.lt_eq_false) :=
  onWords fun a b => decide (a < b) = false → (a < b) = False

theorem bitVecLETrue : (type_of% @Lean.Sym.BitVec.le_eq_true) ↔ (type_of% @Lean.Sym.Nat.le_eq_true) :=
  onWords fun a b => decide (a ≤ b) = true → (a ≤ b) = True

theorem bitVecLEFalse : (type_of% @Lean.Sym.BitVec.le_eq_false) ↔ (type_of% @Lean.Sym.Nat.le_eq_false) :=
  onWords fun a b => decide (a ≤ b) = false → (a ≤ b) = False

def equivalences : List (Name × Name × Name) := [
  (``Lean.Sym.Fin.lt_eq_true, ``Lean.Sym.Nat.lt_eq_true, ``finLTTrue),
  (``Lean.Sym.Fin.lt_eq_false, ``Lean.Sym.Nat.lt_eq_false, ``finLTFalse),
  (``Lean.Sym.Fin.le_eq_true, ``Lean.Sym.Nat.le_eq_true, ``finLETrue),
  (``Lean.Sym.Fin.le_eq_false, ``Lean.Sym.Nat.le_eq_false, ``finLEFalse),
  (``Lean.Sym.BitVec.lt_eq_true, ``Lean.Sym.Nat.lt_eq_true, ``bitVecLTTrue),
  (``Lean.Sym.BitVec.lt_eq_false, ``Lean.Sym.Nat.lt_eq_false, ``bitVecLTFalse),
  (``Lean.Sym.BitVec.le_eq_true, ``Lean.Sym.Nat.le_eq_true, ``bitVecLETrue),
  (``Lean.Sym.BitVec.le_eq_false, ``Lean.Sym.Nat.le_eq_false, ``bitVecLEFalse)]

end NaturalComparison

namespace NaturalBasic

private theorem repeatCommute {α : Type u} (f : α → α) (n : Nat) (x : α) :
    Nat.repeat f n (f x) = f (Nat.repeat f n x) :=
  Nat.rec (motive := fun k => Nat.repeat f k (f x) = f (Nat.repeat f k x))
    rfl (fun _ ih => congrArg f ih) n

theorem repeatPointwise {α : Type u} (f : α → α) (n : Nat) (x : α) :
    Nat.repeat f n x = Nat.repeatTR f n x :=
  Nat.rec (motive := fun k => ∀ a, Nat.repeat f k a = Nat.repeatTR f k a)
    (fun _ => rfl) (fun k ih a => (repeatCommute f k a).symm.trans (ih (f a))) n x

private def RepeatExt {α : Sort u} {β : α → Sort v} (f g : (x : α) → β x) : Prop :=
  (∀ x, f x = g x) → f = g

/-- Extensionality for the two repeat implementations at their four application levels.
The innermost pointwise agreement has a constructive proof above. -/
def RepeatExtensionality : Prop :=
  (∀ (α : Type u) (f : α → α) (n : Nat), RepeatExt (@Nat.repeat α f n) (@Nat.repeatTR α f n)) ∧
  (∀ (α : Type u) (f : α → α), RepeatExt (@Nat.repeat α f) (@Nat.repeatTR α f)) ∧
  (∀ (α : Type u), RepeatExt (@Nat.repeat α) (@Nat.repeatTR α)) ∧
  RepeatExt (@Nat.repeat.{u}) (@Nat.repeatTR.{u})

theorem repeatIff : (type_of% @Nat.repeat_eq_repeatTR.{u}) ↔ RepeatExtensionality.{u} :=
  ⟨fun law => ⟨fun α f n _ => congrArg (fun k => @k α f n) law,
    fun α f _ => congrArg (fun k => @k α f) law,
    fun α _ => congrArg (fun k => @k α) law, fun _ => law⟩,
   fun ext => ext.2.2.2 (fun α => ext.2.2.1 α
     (fun f => ext.2.1 α f (fun n => ext.1 α f n (repeatPointwise f n))))⟩

def Boundary (test : Nat → Nat → Bool) (rel : Nat → Nat → Prop) : Prop :=
  (∀ b, (test 0 b = true) = rel 0 b) ∧
  (∀ a : Nat, (test a.succ 0 = true) = rel a.succ 0)

def Cancel (rel : Nat → Nat → Prop) : Prop :=
  ∀ a b : Nat, rel a.succ b.succ = rel a b

private theorem reflectionBySuccessors (test : Nat → Nat → Bool) (rel : Nat → Nat → Prop)
    (step : ∀ a b, test a.succ b.succ = test a b) :
    (∀ a b, (test a b = true) = rel a b) ↔ (Boundary test rel ∧ Cancel rel) := by
  constructor
  · intro law
    exact ⟨⟨law 0, fun a => law a.succ 0⟩, fun a b =>
      (law a.succ b.succ).symm.trans
        ((congrArg (fun bit => bit = true) (step a b)).trans (law a b))⟩
  · intro ⟨rows, cancel⟩ a
    induction a with
    | zero => exact rows.1
    | succ a ih =>
      intro b
      cases b with
      | zero => exact rows.2 a
      | succ b =>
        exact (congrArg (fun bit => bit = true) (step a b)).trans
          ((ih b).trans (cancel a b).symm)

/-- The two zero boundary rows and successor cancellation of the equality proposition. -/
def EqualityRows : Prop := Boundary Nat.beq Eq ∧ Cancel (@Eq Nat)

/-- The corresponding boundary and cancellation of the negated equality proposition. -/
def InequalityRows : Prop :=
  Boundary (fun a b => !(Nat.beq a b)) (fun a b => a ≠ b) ∧
    Cancel (fun a b => a ≠ b)

theorem beqIff : (type_of% @Nat.beq_eq) ↔ EqualityRows :=
  let proof := reflectionBySuccessors Nat.beq Eq (fun _ _ => rfl)
  ⟨fun law => proof.mp (fun a b => @law a b),
   fun rows => fun {a b} => proof.mpr rows a b⟩

theorem beqTrueIff : (type_of% @Nat.beq_eq_true_eq) ↔ EqualityRows :=
  reflectionBySuccessors Nat.beq Eq (fun _ _ => rfl)

theorem notBeqTrueIff : (type_of% @Nat.not_beq_eq_true_eq) ↔ InequalityRows :=
  reflectionBySuccessors _ _ (fun _ _ => rfl)

theorem notLEIffGE : (type_of% @Nat.not_le_eq) ↔ (type_of% @Nat.not_ge_eq) :=
  ⟨fun law a b => law b a, fun law a b => law b a⟩

theorem notGEIffLE : (type_of% @Nat.not_ge_eq) ↔ (type_of% @Nat.not_le_eq) :=
  notLEIffGE.symm

theorem notLTIffGT : (type_of% @Nat.not_lt_eq) ↔ (type_of% @Nat.not_gt_eq) :=
  ⟨fun law a b => law b a, fun law a b => law b a⟩

theorem notGTIffLT : (type_of% @Nat.not_gt_eq) ↔ (type_of% @Nat.not_lt_eq) :=
  notLTIffGT.symm

def equivalences : List (Name × Name × Name) := [
  (``Nat.repeat_eq_repeatTR, ``RepeatExtensionality, ``repeatIff),
  (``Nat.beq_eq, ``EqualityRows, ``beqIff),
  (``Nat.beq_eq_true_eq, ``EqualityRows, ``beqTrueIff),
  (``Nat.not_beq_eq_true_eq, ``InequalityRows, ``notBeqTrueIff)]

/-- Swapping arguments relates each pair of pinned negated comparisons. -/
def pinnedEquivalences : List (Name × Name × Name) := [
  (``Nat.not_le_eq, ``Nat.not_ge_eq, ``notLEIffGE),
  (``Nat.not_ge_eq, ``Nat.not_le_eq, ``notGEIffLE),
  (``Nat.not_lt_eq, ``Nat.not_gt_eq, ``notLTIffGT),
  (``Nat.not_gt_eq, ``Nat.not_lt_eq, ``notGTIffLT)]

end NaturalBasic

namespace NaturalCastComparison

/-- Nat.ToInt.eq_eq identifies the equality propositions on the two carriers. -/
theorem eqIff : (type_of% @Nat.ToInt.eq_eq) ↔ (type_of% @Int.ofNat.injEq) := by
  constructor
  · intro rule a b
    exact (rule (a := a) (b := b) rfl rfl).symm
  · rintro rule a b _ _ rfl rfl
    exact (rule a b).symm

/-- Comparison with a positive lower bound uses signed subtraction on the integer side. -/
def SuccessorRows : Prop :=
  ∀ a b : Nat, (Nat.succ a ≤ b) = Int.NonNeg (Int.subNatNat b a.succ)

theorem ltIff : (type_of% @Nat.ToInt.lt_eq) ↔ SuccessorRows := by
  constructor
  · intro rule a b
    exact rule (a := a) (b := b) rfl rfl
  · rintro rule a b _ _ rfl rfl
    exact rule a b

/-- The zero lower bound is the additional case required by non-strict comparison. -/
def AllRows : Prop :=
  (type_of% @Nat.ToInt.lt_eq) ∧ ∀ b : Nat, (0 ≤ b) = ((0 : Int) ≤ Int.ofNat b)

theorem leIff : (type_of% @Nat.ToInt.le_eq) ↔ AllRows := by
  constructor
  · intro le
    refine ⟨?_, fun b => le (a := 0) (b := b) rfl rfl⟩
    rintro a b _ _ rfl rfl
    exact le (a := a.succ) (b := b) rfl rfl
  · rintro ⟨lt, zero⟩ a b _ _ rfl rfl
    cases a with
    | zero => exact zero b
    | succ a => exact lt (a := a) (b := b) rfl rfl

def equivalences : List (Name × Name × Name) := [
  (``Nat.ToInt.eq_eq, ``Int.ofNat.injEq, ``eqIff),
  (``Nat.ToInt.lt_eq, ``SuccessorRows, ``ltIff),
  (``Nat.ToInt.le_eq, ``AllRows, ``leIff)]

end NaturalCastComparison

namespace ConstructorNormalization

theorem propextOfDecision
    (lift : type_of% @instDecidableEqOfIff)
    (accept : ∀ (p q : Prop) (h : p ↔ q), @decide (p = q) (@lift p q (.isTrue h)) = true) :
    type_of% @propext :=
  fun {p q} h => @of_decide_eq_true (p = q) (@lift p q (.isTrue h)) (accept p q h)

/-- Adding the same natural to both sides preserves their equality proposition. -/
def AddCancel := ∀ n a b : Nat, (a + n = b + n) = (a = b)

theorem addCancelOfSucc (inject : type_of% @Nat.succ.injEq) : AddCancel := by
  intro n a b
  induction n with
  | zero => rfl
  | succ n prev => exact (inject (a+n) (b+n)).trans prev

/-- The proposition equating two prefixed lists retains every equality of corresponding heads. -/
def PrefixEquality : Prop := ∀ {α : Type u} (s t : List α) (xs ys : List α), s.length = t.length →
  ((s ++ xs) = (t ++ ys)) = List.foldr (fun ab r => ab.1 = ab.2 ∧ r) (xs = ys) (s.zip t)

theorem prefixEqualityOfCons (inject : type_of% @List.cons.injEq.{u}) : PrefixEquality.{u} := by
  intro α s
  induction s with
  | nil =>
    intro t xs ys eq
    cases t with
    | nil => rfl
    | cons _ _ => exact nomatch eq
  | cons a as ih =>
    intro t xs ys eq
    cases t with
    | nil => exact nomatch eq
    | cons b bs =>
      exact (inject a (as ++ xs) b (bs ++ ys)).trans
        (congrArg (fun r : Prop => a = b ∧ r) (ih bs xs ys (Nat.succ.inj eq)))

/-- Adding one is the successor case, so the family of cancellations gives the pinned rule. -/
theorem successorIffAddCancel : (type_of% @Nat.succ.injEq) ↔ AddCancel :=
  ⟨addCancelOfSucc, fun cancel a b => cancel 1 a b⟩

/-- Prefixes of length one recover exactly the two-field constructor comparison. -/
theorem consIffPrefixEquality : (type_of% @List.cons.injEq.{u}) ↔ PrefixEquality.{u} :=
  ⟨prefixEqualityOfCons, fun prefixes {_} x xs y ys => prefixes [x] [y] xs ys rfl⟩

end ConstructorNormalization

namespace ContainerEquality

/-- Equality of the propositions obtained before and after prepending one common head. -/
def CommonHead : Prop := ∀ {α : Type u} (a : α) (xs ys : List α), (a :: xs = a :: ys) = (xs = ys)

/-- Equality of the propositions obtained before and after appending one common element. -/
def CommonLast : Prop := ∀ {α : Type u} (a : α) (xs ys : List α), (xs ++ [a] = ys ++ [a]) = (xs = ys)

theorem leftIff : (type_of% @List.append_cancel_left_eq.{u}) ↔ CommonHead.{u} := by
  constructor
  · intro rule α a xs ys
    exact rule [a] xs ys
  · intro rule α s xs ys
    induction s with
    | nil => rfl
    | cons a s ih => exact (rule a (s ++ xs) (s ++ ys)).trans ih

private theorem snocAppend (l : List α) (x : α) (r : List α) : (l ++ [x]) ++ r = l ++ x :: r := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

private theorem appendNil (l : List α) : l ++ [] = l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih


theorem rightIff : (type_of% @List.append_cancel_right_eq.{u}) ↔ CommonLast.{u} := by
  constructor
  · intro rule α a xs ys
    exact rule xs [a] ys
  · intro rule α xs s ys
    induction s generalizing xs ys with
    | nil => rw [appendNil, appendNil]
    | cons a s ih =>
      rw [← snocAppend xs a s, ← snocAppend ys a s]
      exact (ih (xs ++ [a]) (ys ++ [a])).trans (rule a xs ys)

private theorem bitEq {b c value : Bool} (h : (b = value) ↔ (c = value)) : b = c := by
  cases value <;> cases b <;> cases c <;> first | rfl | cases h.mpr rfl | cases h.mp rfl

private theorem coherent {b c value : Bool} {p q : Prop} (hb : (b = value) = p)
    (hc : (c = value) = q) (h : p ↔ q) : p = q := by
  have eq := bitEq ((Iff.of_eq hb).trans (h.trans (Iff.of_eq hc.symm)))
  exact hb.symm.trans ((congrArg (fun t : Bool => t = value) eq).trans hc)

/-- Logically equivalent list equalities have equal proposition types across element types. -/
def ListEquality : Prop := ∀ {α β : Type u} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (a b : List α) (c d : List β), (a = b ↔ c = d) → (a = b) = (c = d)

theorem ofList (rule : type_of% @List.isEqv_eq.{u}) : ListEquality.{u} := by
  intro α β _ _ _ _ a b c d h
  exact coherent (@rule α _ _ a b) (@rule β _ _ c d) h

theorem listComparisonIff {α : Type u} [BEq α] [LawfulBEq α] (xs ys : List α) :
    xs.isEqv ys (· == ·) = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | cons a xs ih =>
    cases ys with
    | nil => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
    | cons b ys =>
      constructor
      · intro h
        change ((a == b) && xs.isEqv ys (· == ·)) = true at h
        cases hb : a == b with
        | false => rw [hb] at h; cases h
        | true =>
          cases eq_of_beq hb
          exact congrArg (a :: ·) ((ih ys).mp (by rw [hb] at h; exact h))
      · intro h
        cases h
        change ((a == a) && xs.isEqv xs (· == ·)) = true
        rw [beq_self_eq_true]
        exact (ih xs).mpr rfl

/-- Equality normalization across list element types, together with the true and false
comparisons of empty and singleton lists over the one-element type. -/
def ListComparisonNormalization : Prop :=
  ListEquality.{u} ∧
    (true = true) = (([] : List PUnit.{u+1}) = []) ∧
    (false = true) = (([] : List PUnit.{u+1}) = [PUnit.unit])

theorem listComparisonNormalizationIff :
    (type_of% @List.isEqv_eq.{u}) ↔ ListComparisonNormalization.{u} := by
  constructor
  · intro rule
    exact ⟨ofList rule, @rule PUnit _ _ [] [], @rule PUnit _ _ [] [.unit]⟩
  · rintro ⟨normalize, pos, neg⟩ α _ _ xs ys
    have iff := listComparisonIff xs ys
    cases tested : xs.isEqv ys (· == ·) with
    | true =>
      have same := iff.mp tested
      exact pos.trans (normalize ([] : List PUnit) [] xs ys ⟨fun _ => same, fun _ => rfl⟩)
    | false =>
      have different : xs ≠ ys := fun h => Bool.noConfusion (tested.symm.trans (iff.mpr h))
      exact neg.trans (normalize ([] : List PUnit) [.unit] xs ys
        ⟨(fun h => nomatch h), fun h => False.elim (different h)⟩)
/-- The two compared pairs of arrays may have different element types. -/
def ArrayEquality : Prop := ∀ {α β : Type u} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (a b : Array α) (c d : Array β), (a = b ↔ c = d) → (a = b) = (c = d)

theorem ofArray (rule : type_of% @Array.isEqv_eq.{u}) : ArrayEquality.{u} := by
  intro α β _ _ _ _ a b c d h
  exact coherent (@rule α _ _ a b) (@rule β _ _ c d) h

/-- The two pairs of vectors may have different element types and different lengths. -/
def VectorEquality : Prop := ∀ {α β : Type u} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {m n : Nat} (a b : Vector α m) (c d : Vector β n), (a = b ↔ c = d) → (a = b) = (c = d)
/-- The bounds in the public vector comparison are proof-irrelevant. -/
def vectorComparison {α : Type u} [BEq α] {n : Nat} (xs ys : Vector α n) : Bool :=
  Array.isEqvAux xs.toArray ys.toArray (xs.size_toArray.trans ys.size_toArray.symm)
    (· == ·) n (Nat.le_of_eq xs.size_toArray.symm)

abbrev VectorRule : Prop := ∀ {α : Type u} {n : Nat} [BEq α] [LawfulBEq α] {xs ys : Vector α n},
  (vectorComparison xs ys = true) = (xs = ys)

theorem ofVector (rule : VectorRule.{u}) : VectorEquality.{u} := by
  intro α β _ _ _ _ m n a b c d h
  exact coherent (rule (xs := a) (ys := b)) (rule (xs := c) (ys := d)) h

example : (type_of% @Vector.isEqv_eq.{u}) = VectorRule.{u} := rfl

private theorem vectorComparisonIff {α : Type u} {n : Nat} [BEq α] [LawfulBEq α]
    (xs ys : Vector α n) : vectorComparison xs ys = true ↔ xs = ys := by
  rcases xs with ⟨xs, rfl⟩
  rcases ys with ⟨ys, size⟩
  let r (a b : α) := a == b
  have checkedPrefix (i : Nat) (hi : i ≤ xs.size) :
      Array.isEqvAux xs ys size.symm r i hi = true ↔ ∀ j (hj : j < i),
        (xs[j]'(Nat.lt_of_lt_of_le hj hi)) = (ys[j]'(size.symm ▸ Nat.lt_of_lt_of_le hj hi)) := by
    induction i with
    | zero => exact ⟨fun _ j hj => False.elim (Nat.not_lt_zero j hj), fun _ => rfl⟩
    | succ i ih =>
      have both (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
        cases a with
        | false => exact ⟨(fun h => nomatch h), (fun ⟨h, _⟩ => nomatch h)⟩
        | true => exact ⟨fun h => ⟨rfl, h⟩, And.right⟩
      refine (both _ _).trans ⟨?_, ?_⟩
      · rintro ⟨last, prev⟩ j hj
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with eq | lt
        · cases eq; exact eq_of_beq last
        · exact (ih _).mp prev j lt
      · intro agree
        exact ⟨beq_iff_eq.mpr (agree i (Nat.lt_succ_self i)),
          (ih _).mpr (fun j hj => agree j (Nat.lt_succ_of_lt hj))⟩
  refine (checkedPrefix xs.size (Nat.le_refl _)).trans ⟨?_, ?_⟩
  · intro agree
    have same := Array.ext size.symm (fun j h _ => agree j h)
    cases same
    rfl
  · intro h
    have same := congrArg Vector.toArray h
    change xs = ys at same
    cases same
    intro _ _
    rfl

/-- Coherence across lawful element types and the true and false tests on singleton vectors. -/
def VectorComparisonNormalization : Prop :=
  VectorEquality.{u} ∧
    (true = true) = ((#v[none] : Vector (Option PUnit.{u+1}) 1) = #v[none]) ∧
    (false = true) = ((#v[none] : Vector (Option PUnit.{u+1}) 1) = #v[some .unit])

theorem vectorComparisonNormalizationIff : VectorRule.{u} ↔ VectorComparisonNormalization.{u} := by
  constructor
  · intro rule
    exact ⟨ofVector rule, @rule (Option PUnit.{u+1}) 1 _ _ #v[none] #v[none],
      @rule (Option PUnit.{u+1}) 1 _ _ #v[none] #v[some .unit]⟩
  · rintro ⟨normalize, pos, neg⟩ α n _ _ xs ys
    have iff := vectorComparisonIff xs ys
    cases tested : vectorComparison xs ys with
    | true =>
      have same := iff.mp tested
      exact pos.trans (normalize (#v[none] : Vector (Option PUnit.{u+1}) 1) #v[none] xs ys ⟨fun _ => same, fun _ => rfl⟩)
    | false =>
      have apart : xs ≠ ys := fun h => Bool.noConfusion (tested.symm.trans (iff.mpr h))
      exact neg.trans (normalize (#v[none] : Vector (Option PUnit.{u+1}) 1) #v[some .unit] xs ys
        ⟨(fun h => nomatch h), fun h => (apart h).elim⟩)

run_cmd
  unless (← collectAxioms ``vectorComparisonNormalizationIff).isEmpty do
    throwError "the vector comparison equivalence depends on axioms"

/-- Equivalent nonmembership propositions have equal types across lists. -/
def ListAbsence : Prop := ∀ {α β : Type u} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (a : α) (xs : List α) (b : β) (ys : List β), (a ∉ xs ↔ b ∉ ys) → (a ∉ xs) = (b ∉ ys)

theorem ofListSearch (rule : type_of% @List.isNone_idxOf?.{u}) : ListAbsence.{u} := by
  intro α β _ _ _ _ a xs b ys h
  exact coherent (rule (a := a) (l := xs)) (rule (a := b) (l := ys)) h

/-- Equivalent nonmembership propositions have equal types across arrays. -/
def ArrayAbsence : Prop := ∀ {α β : Type u} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (a : α) (xs : Array α) (b : β) (ys : Array β), (a ∉ xs ↔ b ∉ ys) → (a ∉ xs) = (b ∉ ys)

/-- The observer can be specialized to the pinned array search, including its hidden bound proofs. -/
abbrev ArraySearchRule (observe : {α : Type u} → [BEq α] → Array α → α → Bool) : Prop :=
  ∀ {α : Type u} [BEq α] [LawfulBEq α] {xs : Array α} {a : α}, (observe xs a = true) = (a ∉ xs)

theorem ofArraySearch (observe : {α : Type u} → [BEq α] → Array α → α → Bool)
    (rule : ArraySearchRule @observe) : ArrayAbsence.{u} := by
  intro α β _ _ _ _ a xs b ys h
  exact coherent (rule (a := a) (xs := xs)) (rule (a := b) (xs := ys)) h

example : (type_of% @Array.isNone_idxOf?.{u}) =
    ArraySearchRule.{u} (fun {α} [beq : BEq α] xs a => (@Array.idxOf? α beq xs a).isNone) := rfl

def witnesses : List (Name × Name × Name) := [
  (``List.append_cancel_left_eq, ``CommonHead, ``leftIff),
  (``List.append_cancel_right_eq, ``CommonLast, ``rightIff),
  (``List.isEqv_eq, ``ListComparisonNormalization, ``listComparisonNormalizationIff),
  (``Array.isEqv_eq, ``ArrayEquality, ``ofArray),
  (``Vector.isEqv_eq, ``VectorComparisonNormalization, ``vectorComparisonNormalizationIff),
  (``List.isNone_idxOf?, ``ListAbsence, ``ofListSearch),
  (``Array.isNone_idxOf?, ``ArrayAbsence, ``ofArraySearch)]

end ContainerEquality

namespace IntegerComparison

/-- Equivalent instances of the integer relation have equal proposition types. -/
def Coherence (rel : Int → Int → Prop) : Prop :=
  ∀ a b c d : Int, (rel a b ↔ rel c d) → rel a b = rel c d

private theorem ofReflection {bit : Int → Int → Bool} {value : Bool} {rel : Int → Int → Prop}
    (reflect : ∀ a b, (bit a b = value) = rel a b) : Coherence rel :=
  fun a b c d h => ContainerEquality.coherent (reflect a b) (reflect c d) h

abbrev Equality := Coherence (· = ·)
abbrev Inequality := Coherence (· ≠ ·)
abbrev LessEqual := Coherence (· ≤ ·)
abbrev Less := Coherence (· < ·)
abbrev NotLessEqual := Coherence (fun a b => ¬ a ≤ b)
abbrev NotLess := Coherence (fun a b => ¬ a < b)

theorem ofEq (rule : type_of% @Int.beq'_eq) : Equality := ofReflection rule
theorem ofNe (rule : type_of% @Int.beq'_ne) : Inequality := ofReflection rule
theorem ofLE (rule : type_of% @Int.ble'_eq_true) : LessEqual := ofReflection rule
theorem ofLT (rule : type_of% @Int.blt'_eq_true) : Less := ofReflection rule
theorem ofNotLE (rule : type_of% @Int.ble'_eq_false) : NotLessEqual := ofReflection rule
theorem ofNotLT (rule : type_of% @Int.blt'_eq_false) : NotLess := ofReflection rule

def witnesses : List (Name × Name × Name) := [
  (``Int.beq'_eq, ``Equality, ``ofEq), (``Int.beq'_ne, ``Inequality, ``ofNe),
  (``Int.ble'_eq_true, ``LessEqual, ``ofLE), (``Int.blt'_eq_true, ``Less, ``ofLT),
  (``Int.ble'_eq_false, ``NotLessEqual, ``ofNotLE), (``Int.blt'_eq_false, ``NotLess, ``ofNotLT)]

run_cmd
  for (_, _, name) in witnesses do
    unless (← collectAxioms name).isEmpty do throwError "integer comparison witness {name} uses axioms"

end IntegerComparison

namespace ArrowNormalization

theorem trueArrowIff : (type_of% @Lean.true_arrow) ↔ (type_of% @true_implies) := ⟨id, id⟩

theorem trueCongrLeftIff : (type_of% @Lean.true_arrow_congr_left) ↔ (type_of% @true_implies) := by
  constructor
  · exact fun rule q => rule True q rfl
  · intro rule p q hp
    cases hp
    exact rule q

theorem trueCongrRightIff : (type_of% @Lean.true_arrow_congr_right) ↔ (type_of% @true_implies) := by
  constructor
  · exact fun rule q => rule q q rfl
  · exact fun rule q _ hq => (rule q).trans hq

theorem trueCongrIff : (type_of% @Lean.true_arrow_congr) ↔ (type_of% @true_implies) := by
  constructor
  · exact fun rule q => rule True q q rfl rfl
  · intro rule p q q' hp hq
    cases hp
    exact (rule q).trans hq

theorem falseArrowIff : (type_of% @Lean.false_arrow) ↔ (type_of% @false_implies) := ⟨id, id⟩

theorem falseCongrIff : (type_of% @Lean.false_arrow_congr) ↔ (type_of% @false_implies) := by
  constructor
  · exact fun rule q => rule False q rfl
  · intro rule p q hp
    cases hp
    exact rule q

theorem arrowTrueIff : (type_of% @Lean.arrow_true.{u}) ↔ (type_of% @implies_true.{u}) := ⟨id, id⟩

theorem arrowTrueCongrIff : (type_of% @Lean.arrow_true_congr.{u}) ↔ (type_of% @implies_true.{u}) := by
  constructor
  · exact fun rule α => rule α True rfl
  · intro rule α p hp
    cases hp
    exact rule α

/-- With an empty domain, even pointwise equality between arbitrary fibers is vacuous. -/
def EmptyDomainCongruence : Prop :=
  ∀ (q : False → Prop), (∀ h, q h) = (¬ False)

theorem forallFalseIff : (type_of% @forall_false) ↔ EmptyDomainCongruence ∧ (type_of% @not_false_eq_true) := by
  constructor
  · intro rule
    exact ⟨fun q => (rule q).trans (rule (fun _ => False)).symm, rule (fun _ => False)⟩
  · exact fun ⟨collapse, base⟩ q => (collapse q).trans base

theorem propDomainIff : (type_of% @forall_prop_domain_congr) ↔ (type_of% @forall_congr.{0}) := by
  constructor
  · intro rule α p q h
    exact @rule α α p q rfl h
  · intro rule p₁ p₂ q₁ q₂ h₁ h₂
    cases h₁
    exact rule h₂

theorem propFiberIff : (type_of% @pi_congr.{u,0}) ↔ (type_of% @forall_congr.{u}) := by
  constructor <;> intro rule _ _ _ h <;> exact rule h

theorem dependentOfPropDomain (rule : type_of% @forall_prop_domain_congr) :
    type_of% @implies_dep_congr_ctx := by
  intro p₁ p₂ q₁ h₁ q₂ h₂
  exact @rule p₁ p₂ (fun _ => q₁) q₂ h₁ h₂

theorem contextualOfDependent (rule : type_of% @implies_dep_congr_ctx) :
    type_of% @implies_congr_ctx := by
  intro p₁ p₂ q₁ q₂ h₁ h₂
  exact @rule p₁ p₂ q₁ h₁ (fun _ => q₂) h₂

theorem emptyOfDependent (rule : type_of% @implies_dep_congr_ctx) : EmptyDomainCongruence :=
  fun q => (@rule False False False rfl q (fun h => h.elim)).symm

/-- An inhabitant supplies a fiber equality; proof irrelevance makes its index
definitionally equal to every other proof of the antecedent. -/
theorem dependentOfInhabited {p₁ p₂ q₁ : Prop} {q₂ : p₂ → Prop} (h₁ : p₁ = p₂)
    (h₂ : ∀ h, q₁ = q₂ h) (hp : p₂) : (p₁ → q₁) = ((h : p₂) → q₂ h) := by
  cases h₁
  exact congrArg (fun q => p₁ → q) (h₂ hp)

/-- All constant families over False have the same universally quantified proposition. -/
def EmptyArrowCongruence : Prop := ∀ p : Prop, (False → p) = (¬ False)

theorem emptyOfContextual (rule : type_of% @implies_congr_ctx) : EmptyArrowCongruence :=
  fun p => @rule False False p False rfl (fun h => h.elim)

theorem falseImpliesIff : (type_of% @false_implies) ↔ EmptyArrowCongruence ∧ (type_of% @not_false_eq_true) := by
  constructor
  · intro rule
    exact ⟨fun p => (rule p).trans (rule False).symm, rule False⟩
  · exact fun ⟨collapse, base⟩ p => (collapse p).trans base

def witnesses : List (Name × Name × Name) := [
  (``Lean.true_arrow, ``true_implies, ``trueArrowIff),
  (``Lean.true_arrow_congr_left, ``true_implies, ``trueCongrLeftIff),
  (``Lean.true_arrow_congr_right, ``true_implies, ``trueCongrRightIff),
  (``Lean.true_arrow_congr, ``true_implies, ``trueCongrIff),
  (``Lean.false_arrow, ``false_implies, ``falseArrowIff),
  (``Lean.false_arrow_congr, ``false_implies, ``falseCongrIff),
  (``Lean.arrow_true, ``implies_true, ``arrowTrueIff),
  (``Lean.arrow_true_congr, ``implies_true, ``arrowTrueCongrIff),
  (``implies_dep_congr_ctx, ``EmptyDomainCongruence, ``emptyOfDependent),
  (``implies_congr_ctx, ``EmptyArrowCongruence, ``emptyOfContextual)]

end ArrowNormalization

end OmegaChecks.InitBoundaries
