module
prelude
import OmegaInit.Data.Nat.Bitwise.Lemmas

namespace Omega

example (a b n : Nat) :
    Eq (Nat.div (Nat.bitwise Bool.and a b) (Nat.pow 2 n))
      (Nat.bitwise Bool.and (Nat.div a (Nat.pow 2 n)) (Nat.div b (Nat.pow 2 n))) :=
  Nat.bitwise_div_two_pow
example (a b n : Nat) :
    Eq (Nat.mod (Nat.bitwise Bool.or a b) (Nat.pow 2 n))
      (Nat.bitwise Bool.or (Nat.mod a (Nat.pow 2 n)) (Nat.mod b (Nat.pow 2 n))) :=
  Nat.bitwise_mod_two_pow
example (a b n : Nat) :
    Eq (Nat.mul (Nat.bitwise Bool.and a b) (Nat.pow 2 n))
      (Nat.bitwise Bool.and (Nat.mul a (Nat.pow 2 n)) (Nat.mul b (Nat.pow 2 n))) :=
  Nat.bitwise_mul_two_pow
example (a b n : Nat) :
    Eq (Nat.shiftLeft (Nat.bitwise Bool.or a b) n)
      (Nat.bitwise Bool.or (Nat.shiftLeft a n) (Nat.shiftLeft b n)) :=
  Nat.shiftLeft_bitwise_distrib
example (a b n : Nat) :
    Eq (Nat.shiftRight (Nat.bitwise Bool.and a b) n)
      (Nat.bitwise Bool.and (Nat.shiftRight a n) (Nat.shiftRight b n)) :=
  Nat.shiftRight_bitwise_distrib

example (f : Bool → Bool → Bool) (h : Eq (f Bool.false Bool.false) Bool.false) (a b n : Nat) :
    Eq (Nat.div (Nat.bitwise f a b) (Nat.pow 2 n))
      (Nat.bitwise f (Nat.div a (Nat.pow 2 n)) (Nat.div b (Nat.pow 2 n))) :=
  Nat.bitwise_div_two_pow (of_false_false := h)

end Omega
