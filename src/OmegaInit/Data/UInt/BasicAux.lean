module
public import Init.Data.UInt.BasicAux
public import OmegaInit.Data.BitVec.BasicAux
public import OmegaInit.Data.Fin.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (BitVec.ofNat.eq_1 BitVec.ofNatLT.eq_1 BitVec.toNat.eq_1 Fin.Internal.ofNat.congr_simp Fin.ofNat.eq_1 UInt32.ofNat.eq_1 UInt32.ofNatLT.eq_1 instAddUInt32 instAddUSize instLEUSize instLTUSize instSubUInt32 instSubUSize)
end Omega
namespace Omega.Nat
export _root_.Nat (toUInt16 toUInt32 toUInt64 toUInt8 toUSize)
end Omega.Nat
namespace Omega.UInt16
export _root_.UInt16 (instOfNat ofNat ofNatClamp ofNatTruncate toFin toNat toUInt32 toUInt64 toUInt8)
end Omega.UInt16
namespace Omega.UInt32
export _root_.UInt32 (add instOfNat lt_ofNatLT_of_lt ofNat ofNatClamp ofNatLT_lt_of_lt ofNatTruncate sub toFin toUInt16 toUInt64 toUInt8)
end Omega.UInt32
namespace Omega.UInt64
export _root_.UInt64 (instOfNat ofNat ofNatClamp ofNatTruncate toFin toNat toUInt16 toUInt32 toUInt8)
end Omega.UInt64
namespace Omega.UInt8
export _root_.UInt8 (instOfNat ofNatClamp ofNatTruncate toFin toNat toUInt16 toUInt32 toUInt64)
end Omega.UInt8
namespace Omega.USize
export _root_.USize (add decLe decLt instOfNat le lt ofNat ofNatClamp ofNatTruncate sub toFin toNat)
end Omega.USize
