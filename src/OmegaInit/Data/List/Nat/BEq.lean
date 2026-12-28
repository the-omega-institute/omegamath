module
public import Init.Data.List.Nat.BEq
public import OmegaInit.Data.Nat.Lemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.List
export _root_.List (beq_eq_decide beq_eq_isEqv isEqv_eq_decide)
end Omega.List
