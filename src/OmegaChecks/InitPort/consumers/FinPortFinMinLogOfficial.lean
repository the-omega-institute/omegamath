module
prelude
-- Load the pinned well-founded macros before importing their hosted Omega counterparts.
import all Init.Data.Nat.Log2
public import OmegaInit.Data.Fin.Basic
public import OmegaInit.Data.Fin.MinMax
public import OmegaInit.Data.Fin.Log2
import OmegaInit.Data.Nat.Log2
import all Init.Data.Fin.Log2

namespace Omega

private def lo : Fin 3 := Fin.mk 0 (Nat.zero_lt_succ 2)
private def hi : Fin 3 := Fin.mk 2 (Nat.lt_succ_self 2)

example : Eq ((@Min.min _ Fin.instMin lo hi).val) 0 := rfl
example : Eq ((@Max.max _ Fin.instMax lo hi).val) 2 := rfl
example : Eq (Fin.log2 hi).val 1 := rfl
example : Eq (Fin.log2 lo).val 0 := rfl

end Omega
