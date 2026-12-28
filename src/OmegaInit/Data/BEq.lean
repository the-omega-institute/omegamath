module
public import Init.Data.BEq
public import OmegaInit.Core

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (EquivBEq PartialEquivBEq bne_comm bne_eq equivBEq_of_iff_apply_eq instEquivBEqOfLawfulBEq instSymmEqBoolBeqTrueOfPartialEquivBEq)
end Omega
namespace Omega.BEq
export _root_.BEq (comm congr_left congr_right neq_of_beq_of_neq neq_of_neq_of_beq symm symm_false trans)
end Omega.BEq
namespace Omega.EquivBEq
export _root_.EquivBEq (casesOn mk rec recOn toPartialEquivBEq toReflBEq)
end Omega.EquivBEq
namespace Omega.PartialEquivBEq
export _root_.PartialEquivBEq (casesOn mk rec recOn symm trans)
end Omega.PartialEquivBEq
