module
public import Init.Data.Vector.Lex
import all Init.Data.Array.Lex.Lemmas
import all Init.Data.Vector.Lex
public import OmegaChecks.InitPort.Alternatives.RangeLoop
import all OmegaChecks.InitPort.Alternatives.RangeLoop

/-! The list, array and vector comparators inspect the same elements in order. -/
namespace OmegaChecks.InitPort.Alternatives

@[expose] public def Array.lex {α : Type u} [BEq α] (xs ys : _root_.Array α) (lt : α → α → Bool) : Bool :=
  xs.toList.lex ys.toList lt

@[expose] public def Vector.lex {α : Type u} {n : Nat} [BEq α] (xs ys : _root_.Vector α n)
    (lt : α → α → Bool) : Bool := xs.toArray.toList.lex ys.toArray.toList lt

public theorem List.lex_toArray {α : Type u} [BEq α] {lt : α → α → Bool} {xs ys : _root_.List α} :
    Array.lex xs.toArray ys.toArray lt = xs.lex ys lt := rfl

public theorem Array.cons_lex_cons : type_of% (private_decl% @_root_.Array.cons_lex_cons) := by
  intro α inst lt a b xs ys
  rw [← _root_.Array.lex_toList, ← _root_.Array.lex_toList,
    _root_.Array.toList_append, _root_.Array.toList_append]
  rfl

public theorem Array.lex_empty {α : Type u} [BEq α] {lt : α → α → Bool} {xs : _root_.Array α} :
    Array.lex xs #[] lt = false := _root_.List.lex_nil

public theorem Vector.mk_lex_mk {α : Type u} {n : Nat} [BEq α] {lt : α → α → Bool}
    {xs ys : _root_.Array α} {hx : xs.size = n} {hy : ys.size = n} :
    Vector.lex ⟨xs, hx⟩ ⟨ys, hy⟩ lt = Array.lex xs ys lt := rfl


public theorem Array.lex_eq_true_iff_lt : type_of% @_root_.Array.lex_eq_true_iff_lt := by
  intros
  rw [← _root_.Array.lex_toList]
  exact _root_.List.lex_eq_true_iff_lt

public theorem Array.lex_eq_false_iff_ge : type_of% @_root_.Array.lex_eq_false_iff_ge := by
  intros
  rw [← _root_.Array.lex_toList]
  exact _root_.List.lex_eq_false_iff_ge

public theorem Vector.lex_eq_true_iff_lt : type_of% @_root_.Vector.lex_eq_true_iff_lt := by
  intros
  rw [← _root_.Vector.lex_toArray]
  exact Array.lex_eq_true_iff_lt

public theorem Vector.lex_eq_false_iff_ge : type_of% @_root_.Vector.lex_eq_false_iff_ge := by
  intros
  rw [← _root_.Vector.lex_toArray]
  exact Array.lex_eq_false_iff_ge

public theorem Array.le_trans : type_of% @_root_.Array.le_trans := by
  intros
  apply _root_.List.le_trans <;> assumption

public theorem Vector.le_trans : type_of% @_root_.Vector.le_trans := by
  intros
  apply _root_.Array.le_trans <;> assumption

open _root_.Std _root_.Std.PRange

namespace LexLoop

attribute [local instance 1100] OmegaChecks.InitPort.Alternatives.Std.Rco.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfLawfulUpwardEnumerableLTOfMonadOfFiniteIteratorId
private noncomputable def rangeRun (stop start : Nat) {A : Type} (step : (i : Nat) → i < stop → A → ForInStep A) (a : A) : A :=
  Id.run (ForIn'.forIn' (m := Id) (start...stop) a (fun i h acc => step i (Std.Rco.lt_upper_of_mem h) acc))
private theorem model {A : Type} (stop : Nat) (act : (i : Nat) → i < stop → A → ForInStep A)
    (out : Nat → A → A) (finish : ∀ i s, stop ≤ i → out i s = s)
    (step : ∀ i s (hi : i < stop), out i s = match act i hi s with | .done x => x | .yield x => out (i+1) x)
    (P : Nat → Prop) (hp : ∀ i j, UpwardEnumerable.LE i j → P i → P j) (i : Nat) (hi : P i) (s : A) :
    finiteRxoLoop.loop (n := Id) A (fun _ _ _ => True) P hp stop s i hi
      (fun a _ ha c => ⟨act a ha c, trivial⟩) = out i s := by
  generalize hk : stop - i = k
  induction k generalizing i s with
  | zero =>
    have hge : stop ≤ i := Nat.le_of_sub_eq_zero hk
    rw [finish i s hge]
    unfold finiteRxoLoop.loop finiteFix₃
    rw [WellFounded.fix_eq]
    dsimp only
    rw [dite_eq_right (Nat.not_lt_of_ge hge)]
    rfl
  | succ k ih =>
    have hlt : i < stop := by omega
    rw [step i s hlt]
    unfold finiteRxoLoop.loop finiteFix₃
    rw [WellFounded.fix_eq]
    dsimp only
    rw [dite_eq_left hlt]
    cases hs : act i hlt s with
    | done x => rfl
    | yield x =>
      apply ih
      omega

private theorem rangeModel {A : Type} (stop start : Nat) (act : (i : Nat) → i < stop → A → ForInStep A)
    (out : Nat → A → A) (finish : ∀ i s, stop ≤ i → out i s = s)
    (step : ∀ i s (hi : i < stop), out i s = match act i hi s with | .done x => x | .yield x => out (i+1) x)
    (init : A) : rangeRun stop start act init = out start init := by
  exact model stop act out finish step _ (fun _ _ hij hsi => UpwardEnumerable.le_trans hsi hij) _ (UpwardEnumerable.le_refl _) _

private def firstDifference {α : Type u} [BEq α] (lt : α → α → Bool) : List α → List α → Option Bool
  | a :: xs, b :: ys => if lt a b then some true else if a != b then some false else firstDifference lt xs ys
  | _, _ => none

private theorem exhausted {α : Type u} [BEq α] (lt : α → α → Bool) (xs ys : List α) (i : Nat)
    (hi : min xs.length ys.length ≤ i) : firstDifference lt (xs.drop i) (ys.drop i) = none := by
  have bounds : xs.length ≤ i ∨ ys.length ≤ i := by omega
  rcases bounds with h | h
  · rw [List.drop_eq_nil_of_le h]; rfl
  · rw [List.drop_eq_nil_of_le h]
    cases xs.drop i <;> rfl

private abbrev Accumulator := Option Bool × Unit

private def advance {α : Type u} [BEq α] (lt : α → α → Bool) (a b : α) : ForInStep Accumulator :=
  if lt a b then .done (some true, ()) else if a != b then .done (some false, ()) else .yield (none, ())

private theorem scan {α : Type u} [BEq α] (lt : α → α → Bool) (xs ys : List α) :
    rangeRun (min xs.length ys.length) 0
      (fun i hi _ => advance lt (xs[i]'(Nat.lt_of_lt_of_le hi (Nat.min_le_left ..)))
        (ys[i]'(Nat.lt_of_lt_of_le hi (Nat.min_le_right ..)))) (none, ()) = (firstDifference lt xs ys, ()) := by
  let stop := min xs.length ys.length
  let out (i : Nat) (s : Accumulator) : Accumulator :=
    if i < stop then (firstDifference lt (xs.drop i) (ys.drop i), ()) else s
  have finish (i : Nat) (s : Accumulator) (h : stop ≤ i) : out i s = s := ite_eq_right (Nat.not_lt_of_ge h)
  rw [rangeModel _ _ _ out finish]
  · by_cases h : 0 < stop
    · unfold out; rw [ite_eq_left h]; rfl
    · have eq := exhausted lt xs ys 0 (Nat.le_of_not_gt h)
      rw [List.drop_zero, List.drop_zero] at eq
      rw [finish _ _ (Nat.le_of_not_gt h)]
      exact congrArg (fun o => (o, ())) eq.symm
  · intro i s hi
    have hx := Nat.lt_of_lt_of_le hi (Nat.min_le_left xs.length ys.length)
    have hy := Nat.lt_of_lt_of_le hi (Nat.min_le_right xs.length ys.length)
    rw [show out i s = (firstDifference lt (xs.drop i) (ys.drop i), ()) from ite_eq_left hi,
      List.drop_eq_getElem_cons hx, List.drop_eq_getElem_cons hy]
    dsimp only [advance, firstDifference]
    split <;> (try rfl)
    split <;> (try rfl)
    by_cases h : i + 1 < stop
    · exact (ite_eq_left h).symm
    · exact (congrArg (fun o => (o, ())) (exhausted lt xs ys _ (Nat.le_of_not_gt h))).trans (finish _ _ (Nat.le_of_not_gt h)).symm

private theorem result {α : Type u} [BEq α] (lt : α → α → Bool) (xs ys : List α) :
    (firstDifference lt xs ys).getD (decide (xs.length < ys.length)) = xs.lex ys lt := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      rw [List.cons_lex_cons, firstDifference, List.length_cons, List.length_cons,
        show decide (xs.length + 1 < ys.length + 1) = decide (xs.length < ys.length) from
          decide_eq_decide.mpr Nat.succ_lt_succ_iff]
      cases lt a b <;> cases e : a == b <;> simp only [e, bne, Bool.not_false,
        Bool.not_true, Bool.false_and, Bool.true_and, Bool.true_or, Bool.false_or, Bool.false_eq_true,
        ite_true, ite_false, Option.getD_some] <;> exact ih ys

private theorem arrayEquation {α : Type u} [BEq α] (as bs : Array α) (lt : α → α → Bool) :
    OmegaChecks.InitPort.Alternatives.Array.lex as bs lt = (Id.run do
      for h : i in 0...(min as.size bs.size) do
        have : i < min as.size bs.size := Std.Rco.lt_upper_of_mem h
        if lt as[i] bs[i] then return true
        else if as[i] != bs[i] then return false
      return as.size < bs.size) := by
  obtain ⟨xs⟩ := as
  obtain ⟨ys⟩ := bs
  have same := scan lt xs ys
  let observe (s : Accumulator) := s.1.getD (decide (xs.length < ys.length))
  exact (result lt xs ys).symm.trans (congrArg observe same.symm)

private theorem equalScan {α : Type u} [BEq α] (lt : α → α → Bool) (xs ys : List α) (n : Nat)
    (hx : xs.length = n) (hy : ys.length = n) :
    rangeRun n 0 (fun i hi _ =>
      advance lt (xs[i]'(hx.symm ▸ hi)) (ys[i]'(hy.symm ▸ hi))) (none, ()) = (firstDifference lt xs ys, ()) := by
  have h : min xs.length ys.length = n := by rw [hx, hy, Nat.min_self]
  cases h
  exact scan lt xs ys

private theorem vectorEquation {α : Type u} {n : Nat} [BEq α] (xs ys : Vector α n) (lt : α → α → Bool) :
    OmegaChecks.InitPort.Alternatives.Vector.lex xs ys lt = (Id.run do
      for h : i in 0...n do
        if lt xs[i] ys[i] then return true
        else if xs[i] != ys[i] then return false
      return false) := by
  obtain ⟨⟨xs⟩, hx⟩ := xs
  obtain ⟨⟨ys⟩, hy⟩ := ys
  have h := equalScan lt xs ys n hx hy
  have cmp := result lt xs ys
  have len : ¬ xs.length < ys.length := by
    change xs.length = n at hx
    change ys.length = n at hy
    rw [hx, hy]; exact Nat.lt_irrefl n
  rw [decide_eq_false len] at cmp
  exact cmp.symm.trans (congrArg (fun s : Accumulator => s.1.getD false) h.symm)

public theorem _root_.OmegaChecks.InitPort.AlternativeEquations.Array.lex.eq_1 :
    type_of% (private_decl% @arrayEquation) := @arrayEquation

public theorem _root_.OmegaChecks.InitPort.AlternativeEquations.Vector.lex.eq_1 :
    type_of% (private_decl% @vectorEquation) := @vectorEquation

end LexLoop

end OmegaChecks.InitPort.Alternatives
