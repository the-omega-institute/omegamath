module
public import Init.SizeOfLemmas
public import OmegaInit.Data.Char.Basic
public import OmegaInit.SizeOf

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Char.toNat.eq_1 SizeOf.sizeOf.congr_simp UInt16.toNat.eq_1 UInt32.toNat.eq_1 UInt64.toNat.eq_1 UInt8.toNat.eq_1 USize.toNat.eq_1)
end Omega
namespace Omega.BitVec
export _root_.BitVec (sizeOf)
end Omega.BitVec
namespace Omega.Char
export _root_.Char (sizeOf)
end Omega.Char
namespace Omega.Fin
export _root_.Fin (sizeOf)
end Omega.Fin
namespace Omega.Subtype
export _root_.Subtype (sizeOf)
end Omega.Subtype
namespace Omega.UInt16
export _root_.UInt16 (sizeOf)
end Omega.UInt16
namespace Omega.UInt32
export _root_.UInt32 (sizeOf)
end Omega.UInt32
namespace Omega.UInt64
export _root_.UInt64 (sizeOf)
end Omega.UInt64
namespace Omega.UInt8
export _root_.UInt8 (sizeOf)
end Omega.UInt8
namespace Omega.USize
export _root_.USize (sizeOf)
end Omega.USize
