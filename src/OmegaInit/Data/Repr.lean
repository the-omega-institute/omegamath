module
public import Init.Data.Repr
public import OmegaInit.Control.Id
public import OmegaInit.Data.Format.Basic
public import OmegaInit.Data.List.Basic
public import OmegaInit.Data.UInt.BasicAux
public import OmegaInit.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Repr Repr.mk.noConfusion ReprAtom ReprTuple ReprTuple.mk.noConfusion hexDigitRepr instReprAtomBool instReprAtomChar instReprAtomInt instReprAtomNat instReprAtomString instReprAtomUInt16 instReprAtomUInt32 instReprAtomUInt64 instReprAtomUInt8 instReprAtomUSize instReprBool instReprChar instReprDecidable instReprEmpty instReprEmpty.match_1 instReprFin instReprId instReprId_1 instReprList instReprListOfReprAtom instReprNat instReprOption instReprPUnit instReprProdOfReprTuple instReprRaw instReprRaw_1 instReprSigma instReprSourceInfo instReprSourceInfo.repr instReprString instReprSubtype instReprSum instReprTupleOfRepr instReprTupleProdOfRepr instReprUInt16 instReprUInt32 instReprUInt64 instReprUInt8 instReprULift instReprUSize instReprUnit repr reprArg reprPrec reprStr reprTuple)
end Omega
namespace Omega.Bool
export _root_.Bool (repr)
end Omega.Bool
namespace Omega.Char
export _root_.Char (quote quoteCore repr)
end Omega.Char
namespace Omega.Decidable
export _root_.Decidable (repr)
end Omega.Decidable
namespace Omega.List
export _root_.List (repr repr')
end Omega.List
namespace Omega.Nat
export _root_.Nat (digitChar repr reprFast subDigitChar superDigitChar toDigits toDigitsCore toSuperDigits toSuperDigitsAux toSuperscriptString)
end Omega.Nat
namespace Omega.Option
export _root_.Option (repr)
end Omega.Option
namespace Omega.Prod
export _root_.Prod (repr reprTuple)
end Omega.Prod
namespace Omega.Repr
export _root_.Repr (addAppParen casesOn ctorIdx mk noConfusion noConfusionType rec recOn reprPrec)
end Omega.Repr
namespace Omega.ReprAtom
export _root_.ReprAtom (casesOn ctorIdx mk noConfusion noConfusionType rec recOn)
end Omega.ReprAtom
namespace Omega.ReprTuple
export _root_.ReprTuple (casesOn ctorIdx mk noConfusion noConfusionType rec recOn reprTuple)
end Omega.ReprTuple
namespace Omega.Sigma
export _root_.Sigma (repr)
end Omega.Sigma
namespace Omega.String
export _root_.String (quote)
end Omega.String
namespace Omega.Sum
export _root_.Sum (repr)
end Omega.Sum
namespace Omega.USize
export _root_.USize (repr)
end Omega.USize
