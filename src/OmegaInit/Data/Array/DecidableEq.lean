module
public import Init.Data.Array.DecidableEq
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.Nat.Lemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Array
export _root_.Array (beq_eq_decide beq_toList isEqv_eq_decide isEqv_iff_rel)
end Omega.Array
namespace Omega.List
export _root_.List (isEqv_toArray)
end Omega.List
