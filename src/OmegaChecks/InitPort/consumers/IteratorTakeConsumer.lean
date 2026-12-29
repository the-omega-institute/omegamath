module
public import OmegaInit.Data.Iterators.Combinators.Take
public import OmegaInit.Control.Id

private instance : Omega.Std.Iterator Nat Omega.Id Nat where
  IsPlausibleStep _ _ := Omega.True
  step it := match it.internalState with
    | 0 => .deflate ⟨.done, Omega.True.intro⟩
    | n + 1 => .deflate ⟨.yield ⟨n⟩ n, Omega.True.intro⟩

/-- Compile repeated dependent countdown tests after specialization to a concrete iterator. -/
private def takeSum (fuel : Nat)
    (it : Omega.Std.IterM (α := Omega.Std.Iterators.Types.Take (β := Nat) Nat Omega.Id) Omega.Id Nat) : Nat :=
  match fuel with
  | 0 => 0
  | n + 1 => match it.step.inflate with
    | .done _ => 0
    | .skip next _ => takeSum n next
    | .yield next value _ => Omega.Nat.add value (takeSum n next)

public def sumPrefix (limit start : Nat) : Nat :=
  takeSum (limit + 1) (Omega.Std.IterM.take limit (⟨start⟩ : Omega.Std.IterM (α := Nat) Omega.Id Nat))

example : sumPrefix 0 5 = 0 ∧ sumPrefix 2 5 = 7 ∧ sumPrefix 6 3 = 3 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    dsimp +instances [sumPrefix, takeSum, Omega.Std.IterM.step, Omega.Std.IterM.take,
      Omega.Std.Iterators.Types.Take.instIterator, Omega.Std.Iterator.step, Omega.Pure.pure,
      Omega.Bind.bind, Omega.Std.PlausibleIterStep.done, Omega.Std.PlausibleIterStep.yield,
      Omega.Std.Iterators.Types.Take.instIterator.match_1]
    repeat
      rw [Omega.Std.Shrink.inflate_deflate]
      try dsimp +instances only [Omega.HSub.hSub, Omega.Sub.sub]
      try dsimp
