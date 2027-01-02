prelude
import Init.Prelude
import OmegaInit

/-!
A file with `prelude` reads the same notation as the declarations of the strict library. The import
of `Init.Prelude` makes the check compile this file next to Lean's own modules.
-/

open Omega

example : (∃ n : Omega.Nat, n = n) = Omega.Exists fun n : Omega.Nat => n = n := Omega.rfl
example (a : Omega.Nat) : [a].length = Omega.List.length (Omega.List.cons a Omega.List.nil) := Omega.rfl
example (a : Omega.Nat) : #[a] = Omega.List.toArray (Omega.List.cons a Omega.List.nil) := Omega.rfl
example (xs : Omega.List Omega.Nat) (i : Omega.Nat) (h : Omega.LT.lt i xs.length) :
    xs[i] = Omega.GetElem.getElem xs i h := Omega.rfl
example (xs : Omega.Array Omega.Nat) (i j : Omega.Nat) : xs[i:j] = xs.toSubarray i j := Omega.rfl
example (i j : Omega.Nat) : (i...j) = Omega.Std.Rco.mk i j := Omega.rfl
