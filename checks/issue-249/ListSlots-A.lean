import OmegaMath.Combinatorics.ListSlots
open Omega.ListSlots
universe u
variable {α : Type u}
example (marked : α → Bool) (xs : List α) :
    fillSlots (xs.map marked) (xs.filter marked) (xs.filter (!marked ·)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : marked x <;> simp [h, fillSlots, ih]
