module
public import Init.Data.Array.DecidableEq
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.Nat.Lemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.instDecidableEq.match_1 Array.instDecidableEqImpl.match_1 Array.isEmpty.eq_1 Array.isEqv.eq_1 Array.isEqvAux.congr_simp Array.isEqvAux.eq_1 Array.isEqvAux.eq_2)
end Omega
namespace Omega.Array
export _root_.Array (beq_eq_decide beq_toList eq_of_isEqv instDecidableEq instDecidableEqEmp instDecidableEqImpl instLawfulBEq instReflBEq isEqv_eq_decide isEqv_iff_rel isEqv_self isEqv_self_beq isEqv_toList)
end Omega.Array
namespace Omega.List
export _root_.List (beq_toArray isEqv_toArray)
end Omega.List
