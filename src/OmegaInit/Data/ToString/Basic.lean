module
public import Init.Data.ToString.Basic
public import OmegaInit.Prelude
public import OmegaInit.Data.Repr

public section
namespace Omega
export _root_ (ToString instToStringNat)
end Omega
namespace Omega.ToString
export _root_.ToString (casesOn mk rec recOn toString)
end Omega.ToString
