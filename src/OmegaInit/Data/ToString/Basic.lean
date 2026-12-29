module
public import Init.Data.ToString.Basic
public import OmegaInit.Data.Repr
public import OmegaInit.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ToString ToString.mk.noConfusion addParenHeuristic instReprExcept instReprExcept.match_1 instToStringBool instToStringChar instToStringDecidable instToStringDecidable.match_1 instToStringExcept instToStringExcept.match_1 instToStringFin instToStringFormat instToStringId instToStringId_1 instToStringNat instToStringOption instToStringOption.match_1 instToStringPUnit instToStringProd instToStringProd.match_1 instToStringRaw instToStringRaw_1 instToStringSigma instToStringSigma.match_1 instToStringString instToStringSubtype instToStringSum instToStringSum.match_1 instToStringUInt16 instToStringUInt32 instToStringUInt64 instToStringUInt8 instToStringULift instToStringUSize instToStringUnit)
end Omega
namespace Omega.ToString
export _root_.ToString (casesOn ctorIdx mk noConfusion noConfusionType rec recOn toString)
end Omega.ToString
