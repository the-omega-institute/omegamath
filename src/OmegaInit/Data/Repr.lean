module
public import Init.Data.Repr
public import OmegaInit.Data.Format.Basic
public import OmegaInit.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Repr ReprAtom hexDigitRepr instReprAtomInt instReprList instReprListOfReprAtom instReprNat instReprOption instReprRaw instReprString repr reprArg reprPrec)
end Omega
namespace Omega.Char
export _root_.Char (quoteCore)
end Omega.Char
namespace Omega.List
export _root_.List (repr repr')
end Omega.List
namespace Omega.Nat
export _root_.Nat (digitChar repr toDigits toDigitsCore)
end Omega.Nat
namespace Omega.Option
export _root_.Option (repr)
end Omega.Option
namespace Omega.Repr
export _root_.Repr (addAppParen casesOn mk rec recOn reprPrec)
end Omega.Repr
namespace Omega.ReprAtom
export _root_.ReprAtom (casesOn mk rec recOn)
end Omega.ReprAtom
namespace Omega.String
export _root_.String (quote)
end Omega.String
