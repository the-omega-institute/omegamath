prelude
import OmegaMath.Data.Nat

example (a k : Omega.Nat) :
    Omega.Eq ((a.mul k).mul (a.mul k)) ((a.mul a).mul (k.mul k)) :=
  Omega.Nat.square_mul a k

example : Omega.Eq (((2 : Omega.Nat).mul 3).mul ((2 : Omega.Nat).mul 3)) 36 := rfl
example : Omega.Eq (((2 : Omega.Nat).mul 2).mul ((3 : Omega.Nat).mul 3)) 36 := rfl
#reduce ((2 : Omega.Nat).mul 3).mul ((2 : Omega.Nat).mul 3)
#reduce ((2 : Omega.Nat).mul 2).mul ((3 : Omega.Nat).mul 3)
