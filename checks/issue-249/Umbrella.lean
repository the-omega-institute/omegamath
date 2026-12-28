prelude
import OmegaMath

example : Omega.Nat = Nat := rfl
example (n : Omega.Nat) :
    Omega.Nat.fib n.succ.succ = (Omega.Nat.fib n).add (Omega.Nat.fib n.succ) :=
  Omega.Nat.fib_add_two
example : Omega.Nat.fib 10 = 55 := rfl
#eval Omega.Nat.fib 10
