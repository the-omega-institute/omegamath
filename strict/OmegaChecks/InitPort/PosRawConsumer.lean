module
prelude
public import OmegaInit.Data.String.PosRaw
public import OmegaInit.Data.UInt.BasicAux

namespace Omega

@[export omega_test_raw_offset]
public def rawOffset (offset index : Nat) : Nat :=
  let p := String.Pos.Raw.mk index
  let q := String.Pos.Raw.mk offset
  (p.offsetBy q).unoffsetBy q |>.byteIdx

@[export omega_test_raw_distance]
public def rawDistance (lo hi : Nat) : Nat :=
  (String.Pos.Raw.mk lo).byteDistance (String.Pos.Raw.mk hi)

@[export omega_test_raw_byte]
public def rawByte (code index : Nat) : Nat :=
  let text := String.ofList (List.cons (Char.ofNat code) List.nil)
  let p := String.Pos.Raw.mk index
  @dite Nat (Nat.lt index text.rawEndPos.byteIdx) (Nat.decLt index text.rawEndPos.byteIdx)
    (fun h => (String.getUTF8Byte text p h).toNat) (fun _ => 256)

example (xs : ByteArray) (i : Nat) (h : Nat.lt i xs.size) :
    Eq (ByteArray.get xs i) (ByteArray.get xs i h) := rfl

end Omega
