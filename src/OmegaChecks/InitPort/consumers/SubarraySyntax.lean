module
prelude
import OmegaInit.Data.Array.Subarray

example (xs : Omega.Array Nat) (a b : Nat) : Omega.Eq xs[a:b] (Omega.Array.toSubarray xs a b) := Omega.rfl
example (xs : Omega.Array Nat) (a : Nat) : Omega.Eq xs[a:] (Omega.Array.toSubarray xs a xs.size) := Omega.rfl
example (xs : Omega.Array Nat) (b : Nat) : Omega.Eq xs[:b] (Omega.Array.toSubarray xs 0 b) := Omega.rfl
