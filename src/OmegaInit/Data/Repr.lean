module
public import Init.Data.Repr
public import OmegaInit.Data.Format.Basic
public import OmegaInit.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Repr instReprNat reprArg reprPrec)
end Omega
namespace Omega.Nat
export _root_.Nat (digitChar repr toDigits toDigitsCore)
end Omega.Nat
namespace Omega.Repr
export _root_.Repr (addAppParen casesOn mk rec recOn reprPrec)
end Omega.Repr
