module
prelude
public import OmegaInit.Data.Array.Set

@[export omega_test_array_set]
public def arraySet (xs : Omega.Array Nat) (i v : Nat) (h : Omega.Nat.lt i xs.size) :=
  Omega.Array.set xs i v

@[export omega_test_array_set_guarded]
public def arraySetGuarded (xs : Omega.Array Nat) (i v : Nat) := Omega.Array.setIfInBounds xs i v

@[export omega_test_array_set_bang]
public def arraySetBang (xs : Omega.Array Nat) (i v : Nat) := Omega.Array.set! xs i v

example : Omega.Eq (Omega.Array.set (Omega.Array.mkArray3 (0 : Nat) 1 2) 1 9) (Omega.Array.mkArray3 0 9 2) :=
  rfl
