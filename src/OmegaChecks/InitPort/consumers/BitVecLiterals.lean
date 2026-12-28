module
prelude
import OmegaInit.Data.BitVec.Basic

open Omega

example (w : Nat) : Omega.Eq (15#w : Omega.BitVec w) (Omega.BitVec.ofNat w 15) := Omega.rfl
example : Omega.Eq (255#0 : Omega.BitVec 0) (Omega.BitVec.ofNat 0 255) := Omega.rfl

open scoped Omega.BitVec in
example (w i : Nat) (h : Omega.LT.lt i (Nat.pow 2 w)) :
    Omega.Eq (i#'h : Omega.BitVec w) (Omega.BitVec.ofNatLT i h) := Omega.rfl

#check (Omega.BitVec.ofNat 3 7)
open scoped Omega.BitVec in
#check (0#'(Omega.Nat.zero_lt_succ 1) : Omega.BitVec 1)
