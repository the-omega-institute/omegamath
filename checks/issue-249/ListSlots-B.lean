import OmegaMath.Combinatorics.ListSlots
open Omega.ListSlots
universe u
variable {α : Type u}
example (m : List Bool) (c f : List α) (x : α) :
    fillSlots (false :: m) c (x :: f) = x :: fillSlots m c f := by
  rw [fillSlots.eq_2]
