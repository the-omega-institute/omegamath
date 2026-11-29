module
public import Init.Data.List.Nat.BEq

namespace OmegaChecks.InitPort.Alternatives

private theorem indices {xs ys : List α} (r : α → α → Bool) :
    xs.isEqv ys r = true ↔
      ∃ same : xs.length = ys.length, ∀ (i : Nat) (h : i < xs.length), r xs[i] (ys[i]'(same ▸ h)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => ⟨rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩, fun _ => rfl⟩
    | cons y ys => exact ⟨(fun h => nomatch h), (fun ⟨h, _⟩ => nomatch h)⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨(fun h => nomatch h), (fun ⟨h, _⟩ => nomatch h)⟩
    | cons y ys =>
      refine Bool.and_eq_true_iff.trans ⟨?_, ?_⟩
      · rintro ⟨head, tail⟩
        obtain ⟨same, atIndex⟩ := (ih (ys := ys)).mp tail
        refine ⟨congrArg Nat.succ same, ?_⟩
        intro i h
        cases i with
        | zero => exact head
        | succ i => exact atIndex i (Nat.lt_of_succ_lt_succ h)
      · rintro ⟨same, indexed⟩
        exact ⟨indexed 0 (Nat.zero_lt_succ _), (ih (ys := ys)).mpr
          ⟨Nat.succ.inj same, fun i h => indexed (i+1) (Nat.succ_lt_succ h)⟩⟩

public theorem List.isEqv_eq_decide : type_of% @_root_.List.isEqv_eq_decide := by
  intro α xs ys r
  apply Bool.eq_iff_iff.mpr
  split
  next same =>
    exact (indices r).trans ⟨fun ⟨_, atIndex⟩ => decide_eq_true atIndex,
      fun h => ⟨same, of_decide_eq_true h⟩⟩
  next different =>
    exact ⟨fun h => ((indices r).mp h).elim fun same _ => (different same).elim, fun h => nomatch h⟩

public theorem List.beq_eq_isEqv : type_of% @_root_.List.beq_eq_isEqv := by
  intro α inst xs ys
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => exact congrArg (fun tail => (x == y) && tail) (ih (ys := ys))

end OmegaChecks.InitPort.Alternatives
