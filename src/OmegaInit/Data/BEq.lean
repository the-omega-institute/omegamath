module
public import Init.Data.BEq
public import OmegaInit.Core

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (EquivBEq PartialEquivBEq instEquivBEqOfLawfulBEq instSymmEqBoolBeqTrueOfPartialEquivBEq)
end Omega
namespace Omega.BEq
export _root_.BEq (symm)
end Omega.BEq
namespace Omega.PartialEquivBEq
export _root_.PartialEquivBEq (casesOn mk rec recOn symm trans)
end Omega.PartialEquivBEq

namespace Omega.EquivBEq
export _root_.EquivBEq (casesOn mk rec recOn toPartialEquivBEq toReflBEq)
end Omega.EquivBEq
