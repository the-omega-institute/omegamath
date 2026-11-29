module

public import Mathlib.Computability.Halting
public import OmegaChecks.InitInventory.Collector
public import OmegaChecks.InitInventory.FilterMapLoops
public import OmegaChecks.InitInventory.Order
public import OmegaChecks.InitInventory.StringSearchLoops
import all Init.Data.Slice.Operations
import all Init.Data.Iterators.ToIterator

/-! Computability boundary for the official iterator interface, in pinned Mathlib. -/

public section

namespace OmegaChecks.InitBoundaries.Collector
open Nat.Partrec (Code)
open Std Std.Iterators

private theorem boundedSignal_iff_halts (c : Code) (input : Nat) :
    (∃ fuel, (Code.evaln fuel c input).isSome = true) ↔ (c.eval input).Dom := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨fuel, hit⟩
    obtain ⟨value, h⟩ := Option.isSome_iff_exists.mp hit
    exact ⟨value, Code.evaln_complete.mpr ⟨fuel, h⟩⟩
  · rintro ⟨value, h⟩
    obtain ⟨fuel, hit⟩ := Code.evaln_complete.mp h
    exact ⟨fuel, Option.isSome_iff_exists.mpr ⟨value, hit⟩⟩

/-- The default decisions of the original interface would decide the halting of partial
recursive codes on each fixed input by testing their bounded evaluations. -/
theorem not_computable_inhabited_decision
    (make : type_of% @Classical.decidableInhabited) (input : Nat) :
    ¬ Computable (fun c : Code => ClassicalConsequences.inhabitedDecisionBit make
      (fun fuel => (Code.evaln fuel c input).isSome)) := by
  intro computes
  apply ComputablePred.halting_problem input
  apply ComputablePred.of_eq (p := fun c : Code => ClassicalConsequences.inhabitedDecisionBit make
    (fun fuel => (Code.evaln fuel c input).isSome) = true)
  · exact ⟨inferInstance, by simpa using computes⟩
  · intro c
    exact (ClassicalConsequences.inhabitedDecisionBit_iff make _).trans
      (boundedSignal_iff_halts c input)

/-- Compare the bounded evaluation stream of a code with the constantly false stream using
the selector at its pinned universe. The negative equality tag detects termination. -/
def differentFromZeroStream (select : type_of% @Classical.typeDecidableEq.{1}) (c : Code)
    (input : Nat) : Bool :=
  !(ClassicalConsequences.streamIsZero select (fun fuel => (Code.evaln fuel c input).isSome))

theorem differentFromZeroStream_iff (select : type_of% @Classical.typeDecidableEq.{1})
    (c : Code) (input : Nat) :
    differentFromZeroStream select c input = true ↔ (c.eval input).Dom := by
  let signal := fun fuel => (Code.evaln fuel c input).isSome
  change (!ClassicalConsequences.streamIsZero select signal) = true ↔ _
  rw [Bool.not_eq_true', Bool.eq_false_iff, ← boundedSignal_iff_halts]
  apply (not_congr (ClassicalConsequences.streamIsZero_iff select signal)).trans
  constructor
  · intro different
    by_contra absent
    apply different
    funext fuel
    exact Bool.eq_false_iff.mpr (fun present => absent ⟨fuel, present⟩)
  · rintro ⟨fuel, present⟩ same
    exact Bool.noConfusion (present.symm.trans (congrFun same fuel))

/-- Even on bounded-evaluation streams, the original polymorphic equality operation cannot
give a total computable comparison with zero. Each fixed input gives the halting problem. -/
theorem not_computable_stream_equality (select : type_of% @Classical.typeDecidableEq.{1})
    (input : Nat) :
    ¬ Computable (fun c : Code => differentFromZeroStream select c input) := by
  intro computes
  apply ComputablePred.halting_problem input
  apply ComputablePred.of_eq (p := fun c : Code => differentFromZeroStream select c input = true)
  · exact ⟨inferInstance, by simpa using computes⟩
  · intro c
    exact differentFromZeroStream_iff select c input

/-- The raw finiteness bit required by the pinned `Take.Rel.eq_1` is noncomputable
on bounded simulations, even with natural-number states, unit outputs and no skips. -/
theorem not_computable_take_finiteness_bit
    (classify : ∀ [Iterator Nat Id Unit] [Productive Nat Id], Decidable (Finite Nat Id))
    (input : Nat) : ¬ Computable (fun c : Code =>
      takeSearchBit (@classify) (fun fuel => (Code.evaln fuel c input).isSome)) := by
  intro computes
  apply ComputablePred.halting_problem input
  apply ComputablePred.of_eq (p := fun c : Code =>
    takeSearchBit (@classify) (fun fuel => (Code.evaln fuel c input).isSome) = true)
  · exact ⟨inferInstance, by simpa using computes⟩
  · intro c
    exact (takeSearchBit_iff (@classify) _).trans (boundedSignal_iff_halts c input)

/-- On the bounded-evaluation streams of partial recursive codes, any total collector
agreeing with the pinned finite collector yields a Boolean test outside the computable
functions. The input of each simulated code may be fixed in advance. -/
theorem not_computable_collector_halting_test
    (collect : type_of% (@Std.Iter.toList.{0}))
    (correct : ∀ {α β : Type} [Iterator α Id β] [Finite α Id] (it : Iter (α := α) β),
      collect it = it.toList) (input : Nat) :
    ¬ Computable (fun c : Code =>
      let signal := fun fuel => (Code.evaln fuel c input).isSome
      @decide (∃ fuel, signal fuel = true)
        (limitedOmniscienceFromCollector @collect correct signal)) := by
  intro computable
  apply ComputablePred.halting_problem input
  apply ComputablePred.of_eq _ (fun c => boundedSignal_iff_halts c input)
  exact ⟨fun c => limitedOmniscienceFromCollector @collect correct
    (fun fuel => (Code.evaln fuel c input).isSome), computable⟩

/-- A total observation locating a hit of every monotone Boolean signal bounds a halting computation. -/
private theorem not_computable_signal_bound (observe : (Nat → Bool) → Nat)
    (detects : ∀ (g : Nat → Bool), (∀ i, g i = true → g (i+1) = true) →
      ∀ {n}, g n = true → g (observe g) = true) (input : Nat) :
    ¬ Computable (fun c : Code => observe (fun fuel => (Code.evaln fuel c input).isSome)) := by
  intro computable
  let bound := fun c : Code =>
    observe (fun fuel => (Code.evaln fuel c input).isSome)
  have test : Computable (fun c : Code => (Code.evaln (bound c) c input).isSome) :=
    Primrec.option_isSome.to_comp.comp
      (Code.primrec_evaln.to_comp.comp
        ((computable.pair Computable.id).pair (Computable.const input)))
  apply ComputablePred.halting_problem input
  apply ComputablePred.of_eq (p := fun c : Code => (Code.evaln (bound c) c input).isSome = true)
  · exact ⟨inferInstance, by simpa using test⟩
  · intro c
    constructor
    · exact fun hit => (boundedSignal_iff_halts c input).mp ⟨_, hit⟩
    · intro halts
      obtain ⟨k, hit⟩ := (boundedSignal_iff_halts c input).mpr halts
      refine detects
        (fun fuel => (Code.evaln fuel c input).isSome) (fun i before => ?_) (n := k) hit
      obtain ⟨value, h⟩ := Option.isSome_iff_exists.mp before
      exact Option.isSome_iff_exists.mpr ⟨value, Code.evaln_mono (Nat.le_succ i) h⟩

/-- The observation extracted from a finite map, filter, or fold equation cannot run
as a total computable function on all bounded evaluations at any fixed input. -/
theorem not_computable_filter_map_count (counter : FilterMapEquations.FiniteCount) (input : Nat) :
    ¬ Computable (fun c : Code => searchOutputLength (@counter.val)
      (fun fuel => (Code.evaln fuel c input).isSome)) :=
  not_computable_signal_bound _ (fun g => signalAtSearchOutputLength (@counter.val) counter.property g) input

/-- Apply an all/any observation to the iterator emitting the first successful
bounded simulation. On a halting program the predicate tests its unique result. -/
def readsZero {all : Bool} (reader : FilterMapEquations.SingletonBit all) (c : Code) (input : Nat) : Bool :=
  FilterMapEquations.observeFirst reader (fun k => (Code.evaln k c input).isSome)
    (fun k => Code.evaln k c input == some 0)

theorem readsZero_of_returns {all : Bool} (reader : FilterMapEquations.SingletonBit all) {c : Code}
    {input output : Nat} (h : output ∈ c.eval input) : readsZero reader c input = (output == 0) := by
  obtain ⟨fuel, atFuel⟩ := Code.evaln_complete.mp h
  have hit := Option.isSome_iff_exists.mpr ⟨output, atFuel⟩
  obtain ⟨k, present, bit⟩ := FilterMapEquations.observeFirst_spec reader
    (fun k => (Code.evaln k c input).isSome) (fun k => Code.evaln k c input == some 0) (n := fuel)
    (fun i seen => by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp seen
      exact Option.isSome_iff_exists.mpr ⟨x, Code.evaln_mono (Nat.le_succ i) hx⟩) hit
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp present
  have same : x = output := Part.mem_unique (Code.evaln_sound hx) h
  simpa [readsZero, hx, same] using bit

/-- A computable reader would predict whether a terminating program returns zero.
Kleene's fixed point applied to the opposite constant program contradicts each possible answer. -/
theorem not_computable_filter_map_bit {all : Bool} (reader : FilterMapEquations.SingletonBit all)
    (input : Nat) : ¬ Computable (fun c : Code => readsZero reader c input) := by
  intro compute
  obtain ⟨c, eqn⟩ := Code.fixed_point
    (compute.cond (Computable.const (Code.const 1)) (Computable.const (Code.const 0)))
  have self := congrFun eqn input
  cases result : readsZero reader c input with
  | false =>
    have returns : 0 ∈ c.eval input := by
      rw [← self]
      simp [result, Code.eval_const]
    simpa [result] using readsZero_of_returns reader returns
  | true =>
    have returns : 1 ∈ c.eval input := by
      rw [← self]
      simp [result, Code.eval_const]
    simpa [result] using readsZero_of_returns reader returns

/-- Matching index zero on every finite iterator already forces a noncomputable
output on the iterators that search bounded program simulations. -/
theorem not_computable_lookup_zero_of_finite_agreement (lookup : type_of% @Iter.atIdxSlow?.{0})
    (correct : ∀ {α β : Type} [Iterator α Id β] [Finite α Id] (it : Iter (α := α) β),
      lookup 0 it = it.atIdxSlow? 0) (input : Nat) :
    ¬ Computable (fun c : Code => firstSignalIndex @lookup (fun fuel => (Code.evaln fuel c input).isSome)) :=
  not_computable_signal_bound _ (fun g => firstSignalIndex_hits @lookup correct g) input

/-- Even at index zero, the raw natural returned by the official lookup on bounded program
simulations cannot be computed for all codes on a fixed input. -/
theorem not_computable_lookup_zero (input : Nat) :
    ¬ Computable (fun c : Code => firstSignalIndex (@Iter.atIdxSlow?)
      (fun fuel => (Code.evaln fuel c input).isSome)) :=
  not_computable_lookup_zero_of_finite_agreement (@Iter.atIdxSlow?) (fun _ => rfl) input

set_option linter.deprecated false in
/-- The deprecated partial view runs the same unrestricted lookup. -/
theorem not_computable_partial_lookup_zero (input : Nat) :
    ¬ Computable (fun c : Code => firstSignalIndex (fun i it => Iter.Partial.atIdxSlow? i ⟨it⟩)
      (fun fuel => (Code.evaln fuel c input).isSome)) :=
  not_computable_lookup_zero input

/-- The search index itself bounds the halting time whenever the program halts.
This follows from the original fixed-point equation for the candidate search. -/
theorem not_computable_find_index (search : type_of% @Lean.Order.Example.find)
    (law : InternalOrder.SearchEquation search) (input : Nat) :
    ¬ Computable (fun c : Code =>
      (search (fun fuel => (Code.evaln fuel c input).isSome) 0).getD 0) :=
  not_computable_signal_bound _ (fun f _ n hit =>
    (InternalOrder.signalAtSearchResult search law f).mpr ⟨n, hit⟩) input

/-- Even the length of the output on a single family of bounded-evaluation iterators
is not a computable function of the partial recursive program. -/
theorem not_computable_search_output_length
    (measure : ∀ {α β : Type} [Iterator α Id β], Iter (α := α) β → Nat)
    (correct : ∀ {α β : Type} [Iterator α Id β] [Finite α Id] (it : Iter (α := α) β),
      measure it = it.toList.length) (input : Nat) :
    ¬ Computable (fun c : Code =>
      searchOutputLength (@measure) (fun fuel => (Code.evaln fuel c input).isSome)) :=
  not_computable_signal_bound _ (signalAtSearchOutputLength (@measure) correct) input

/-- Counting strings emitted by a finite iterator is enough to observe its stopping time. -/
theorem not_computable_string_list_length (collect : type_of% @Std.Iter.toStringList)
    (correct : ∀ {α β : Type} [Iterator α Id β] [Finite α Id] [ToString β] (it : Iter (α := α) β),
      collect it = it.toStringList) (input : Nat) :
    ¬ Computable (fun c : Code => searchOutputLength
      (fun {α β} [Iterator α Id β] it => letI : ToString β := ⟨fun _ => ""⟩; (collect it).length)
      (fun fuel => (Code.evaln fuel c input).isSome)) := by
  apply not_computable_search_output_length
  intro α β iter finite it
  let _ : ToString β := ⟨fun _ => ""⟩
  change (collect it).length = it.toList.length
  rw [correct, Iter.toStringList, Iter.toList_map, List.length_map]

/-- The size of the array returned by the string collector gives the same observation. -/
theorem not_computable_string_array_size (collect : type_of% @Std.Iter.toStringArray)
    (correct : ∀ {α β : Type} [Iterator α Id β] [Finite α Id] [ToString β] (it : Iter (α := α) β),
      collect it = it.toStringArray) (input : Nat) :
    ¬ Computable (fun c : Code => searchOutputLength
      (fun {α β} [Iterator α Id β] it => letI : ToString β := ⟨fun _ => ""⟩; (collect it).size)
      (fun fuel => (Code.evaln fuel c input).isSome)) := by
  apply not_computable_string_list_length (fun it => (collect it).toList)
  intro α β iter finite fmt it
  rw [correct, Iter.toStringArray, Iter.toStringList, Iter.toList_toArray]

/-- Rendering each item as one character makes the joined length count all finite outputs. -/
theorem not_computable_join_string_length (join : type_of% @Std.Iter.joinString)
    (correct : ∀ {α β : Type} [Iterator α Id β] [Finite α Id] [ToString β] (it : Iter (α := α) β),
      join it = String.join (it.toList.map toString)) (input : Nat) :
    ¬ Computable (fun c : Code => searchOutputLength
      (fun {α β} [Iterator α Id β] it =>
        letI : ToString β := ⟨fun _ => String.singleton 'x'⟩
        (join it).toList.length)
      (fun fuel => (Code.evaln fuel c input).isSome)) := by
  apply not_computable_search_output_length
  intro α β iter finite it
  letI : ToString β := ⟨fun _ => String.singleton 'x'⟩
  change (join it).toList.length = it.toList.length
  rw [correct]
  exact markerLength _

/-- The empty separator gives the same output length for the original intercalation interface. -/
theorem not_computable_intercalate_string_length (join : type_of% @Std.Iter.intercalateString)
    (correct : ∀ {α β : Type} [Iterator α Id β] [Finite α Id] [ToString β]
      (s : String.Slice) (it : Iter (α := α) β), join s it = s.copy.intercalate (it.toList.map toString))
    (input : Nat) :
    ¬ Computable (fun c : Code => searchOutputLength
      (fun {α β} [Iterator α Id β] it =>
        letI : ToString β := ⟨fun _ => String.singleton 'x'⟩
        (join "".toSlice it).toList.length)
      (fun fuel => (Code.evaln fuel c input).isSome)) := by
  apply not_computable_join_string_length (fun it => join "".toSlice it)
  intro α β iter finite fmt it
  rw [correct, String.copy_toSlice, emptyIntercalate_eq_join]

/-- A loop with the pinned law on finite identity-monad iterators cannot compute even
the output count of all bounded program simulations at one fixed input. -/
theorem not_computable_lawful_loop_length
    (loop : type_of% (@Std.IteratorLoop.defaultImplementation.{0, 0, 0, 0}))
    (laws : ∀ {α β : Type} [inst : Iterator α Id β] [Finite α Id],
      letI := @loop β α Id Id _ inst
      LawfulIteratorLoop α Id Id) (input : Nat) :
    ¬ Computable (fun c : Code => searchOutputLength
      (fun {α β} [inst : Iterator α Id β] it => letI := @loop β α Id Id _ inst; it.length)
      (fun fuel => (Code.evaln fuel c input).isSome)) := by
  apply not_computable_search_output_length
  intro α β inst finite it
  let := @loop β α Id Id _ inst
  let := @laws α β inst finite
  exact Iter.length_toList_eq_length.symm

/-- Use the iterator itself as the representation of a slice, with its original step function. -/
def iteratorSliceLength
    (measure : ∀ {γ α β : Type} [ToIterator (Slice γ) Id α β] [Iterator α Id β], Slice γ → Nat)
    {α β : Type} [Iterator α Id β] (it : Iter (α := α) β) : Nat :=
  letI := ToIterator.of (γ := Slice (Iter (α := α) β)) α (fun s => s.internalRepresentation)
  measure (Slice.mk it)

/-- A total slice observation that gives the pinned list length on all finite slices
has a noncomputable output length on the bounded simulations of partial recursive codes. -/
theorem not_computable_slice_output_length
    (measure : ∀ {γ α β : Type} [ToIterator (Slice γ) Id α β] [Iterator α Id β], Slice γ → Nat)
    (correct : ∀ {γ α β : Type} [ToIterator (Slice γ) Id α β] [Iterator α Id β] [Finite α Id]
      (s : Slice γ), measure s = s.toList.length) (input : Nat) :
    ¬ Computable (fun c : Code =>
      searchOutputLength (@iteratorSliceLength @measure) (fun fuel => (Code.evaln fuel c input).isSome)) := by
  apply not_computable_search_output_length
  intro α β iter fin it
  let _ := ToIterator.of (γ := Slice (Iter (α := α) β)) α (fun s => s.internalRepresentation)
  exact correct (Slice.mk it)

open String.Slice.Pattern

/-- The raw accumulator from a zero-width forward search on a single byte can bound
a halting computation for every program, even at a fixed input. -/
theorem not_computable_forward_stop_index
    (run : type_of% @ToForwardSearcher.DefaultForwardSearcher.instIteratorLoopIdSearchStep)
    (correct : ∀ {ρ : Type} (pat : ρ) {s : String.Slice} [inst : ForwardPattern pat],
      letI := @run ρ pat s inst
      LawfulIteratorLoop (ToForwardSearcher.DefaultForwardSearcher pat s) Id Id) (input : Nat) :
    ¬ Computable (fun c : Code => forwardStopIndex @run (fun fuel => (Code.evaln fuel c input).isSome)) :=
  not_computable_signal_bound _ (fun _ => hitAtForwardStopIndex @run correct) input

/-- The raw accumulator from a zero-width backward search on a single byte can bound
a halting computation for every program, even at a fixed input. -/
theorem not_computable_backward_stop_index
    (run : type_of% @ToBackwardSearcher.DefaultBackwardSearcher.instIteratorLoopIdSearchStep)
    (correct : ∀ {ρ : Type} (pat : ρ) {s : String.Slice} [inst : BackwardPattern pat],
      letI := @run ρ pat s inst
      LawfulIteratorLoop (ToBackwardSearcher.DefaultBackwardSearcher pat s) Id Id) (input : Nat) :
    ¬ Computable (fun c : Code => backwardStopIndex @run (fun fuel => (Code.evaln fuel c input).isSome)) :=
  not_computable_signal_bound _ (fun _ => hitAtBackwardStopIndex @run correct) input

end OmegaChecks.InitBoundaries.Collector
