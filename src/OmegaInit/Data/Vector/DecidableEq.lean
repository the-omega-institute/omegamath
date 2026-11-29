module
public import Init.Data.Vector.DecidableEq
public import OmegaInit.Data.Vector.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Vector
export _root_.Vector (beq_eq_decide eq_of_isEqv instLawfulBEq instReflBEq isEqv_eq_decide isEqv_iff_rel isEqv_self isEqv_self_beq isEqv_toArray)
end Omega.Vector
