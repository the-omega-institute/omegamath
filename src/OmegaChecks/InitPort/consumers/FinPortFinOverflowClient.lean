module
prelude
public import OmegaInit.Data.Fin.OverflowAware

namespace Omega

private def start : Fin 3 := Fin.mk 0 (Nat.zero_lt_succ 2)

example : Eq (start.addNat? 3) Option.none := rfl
example : Eq (start.addNat? 2) (Option.some (Fin.mk 2 (Nat.lt_succ_self 2))) := rfl
example (n : Nat) (i : Fin n) : Eq (i.addNat? 0) (Option.some i) := Fin.addNat?_zero

end Omega
