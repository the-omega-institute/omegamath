module
public import Init.Data.BEq
public import OmegaInit.Core

public section

namespace Omega
export _root_ (PartialEquivBEq instSymmEqBoolBeqTrueOfPartialEquivBEq)
end Omega

namespace Omega.PartialEquivBEq
export _root_.PartialEquivBEq (casesOn mk rec recOn symm trans)
end Omega.PartialEquivBEq

namespace Omega.BEq
export _root_.BEq (symm)
end Omega.BEq
