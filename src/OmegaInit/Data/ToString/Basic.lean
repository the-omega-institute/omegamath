module
public import Init.Data.ToString.Basic
public import OmegaInit.Data.Repr
public import OmegaInit.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ToString instToStringFormat instToStringNat instToStringString instToStringUInt8)
end Omega
namespace Omega.ToString
export _root_.ToString (casesOn mk rec recOn toString)
end Omega.ToString
