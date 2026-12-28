module
prelude
public import OmegaInit.Data.UInt.BasicAux

namespace Omega

@[export omega_test_unsigned_conversions]
public def unsignedConversions (n : Nat) : List Nat :=
  let b := Nat.toUInt8 n
  let s := Nat.toUInt16 n
  let i := Nat.toUInt32 n
  let l := Nat.toUInt64 n
  let w := Nat.toUSize n
  let tail := List.cons s.toUInt8.toNat List.nil
  let tail := List.cons i.toUInt64.toNat (List.cons l.toUInt32.toNat (List.cons i.toUInt16.toNat tail))
  let tail := List.cons (USize.ofNatClamp n).toFin.val (List.cons b.toUInt16.toNat (List.cons s.toUInt32.toNat tail))
  let tail := List.cons (UInt16.ofNatClamp n).toFin.val (List.cons (UInt32.ofNatClamp n).toFin.val (List.cons (UInt64.ofNatClamp n).toFin.val tail))
  let tail := List.cons l.toNat (List.cons w.toNat (List.cons (UInt8.ofNatClamp n).toFin.val tail))
  List.cons b.toNat (List.cons s.toNat (List.cons i.toNat tail))

@[export omega_test_unsigned_arithmetic]
public def unsignedArithmetic (a b : Nat) : List Nat :=
  let x := Nat.toUInt32 a
  let y := Nat.toUInt32 b
  let u := Nat.toUSize a
  let v := Nat.toUSize b
  let tail := List.cons (USize.sub u v).toNat (List.cons (@ite Nat (USize.lt u v) (USize.decLt u v) 1 0) (List.cons (@ite Nat (USize.le u v) (USize.decLe u v) 1 0) List.nil))
  List.cons (UInt32.add x y).toNat (List.cons (UInt32.sub x y).toNat (List.cons (USize.add u v).toNat tail))

end Omega
