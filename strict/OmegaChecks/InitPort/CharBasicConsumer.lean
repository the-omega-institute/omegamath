module
prelude
public import OmegaInit.Data.Char.Basic

namespace Omega

@[export omega_test_char_codes]
public def characterCodes (n : Nat) : List Nat :=
  let c := Char.ofNat n
  let bytes := List.cons c.toUInt8.toNat (List.cons (Char.ofUInt8 n.toUInt8).toNat List.nil)
  List.cons c.toNat (List.cons c.toLower.toNat (List.cons c.toUpper.toNat bytes))

@[export omega_test_char_classes]
public def characterClasses (n : Nat) : List Bool :=
  let c := Char.ofNat n
  let digits := List.cons c.isDigit (List.cons c.isHexDigit (List.cons c.isAlphanum List.nil))
  let letters := List.cons c.isUpper (List.cons c.isLower (List.cons c.isAlpha digits))
  List.cons c.isWhitespace letters

end Omega
