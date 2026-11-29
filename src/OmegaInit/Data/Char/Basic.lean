module
public import Init.Data.Char.Basic
public import OmegaInit.Data.UInt.BasicAux

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (isValidChar)
end Omega
namespace Omega.Char
export _root_.Char (instDecidableLe instDecidableLt instInhabited instLE instLT isAlpha isAlphanum isDigit isHexDigit isLower isUpper isValidCharNat isValidChar_of_isValidCharNat isValidChar_zero isValidUInt32 isWhitespace le lt ofUInt8 toLower toNat toUInt8 toUpper)
end Omega.Char
