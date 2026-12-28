module
public import Init.GrindInstances.Ring.UInt
public import OmegaInit.Data.UInt.Lemmas
public import OmegaInit.Grind.Ring.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (UInt16.instOfNat.eq_1 UInt16.ofInt.eq_1 UInt32.instOfNat.eq_1 UInt32.ofInt.eq_1 UInt64.instOfNat.eq_1 UInt64.ofInt.eq_1 UInt8.instOfNat.eq_1 UInt8.ofInt.eq_1 USize.instOfNat.eq_1)
end Omega
namespace Omega.Lean.Grind
export _root_.Lean.Grind (instCommRingUInt16 instCommRingUInt32 instCommRingUInt64 instCommRingUInt8 instCommRingUSize instIsCharPUInt16OfNatNat instIsCharPUInt32OfNatNat instIsCharPUInt64OfNatNat instIsCharPUInt8OfNatNat instIsCharPUSizeHPowNatOfNatNumBits)
end Omega.Lean.Grind
namespace Omega.UInt16
export _root_.UInt16 (intCast intCast_neg intCast_ofNat natCast ofNat_mod_size')
end Omega.UInt16
namespace Omega.UInt32
export _root_.UInt32 (intCast intCast_neg intCast_ofNat natCast ofNat_mod_size')
end Omega.UInt32
namespace Omega.UInt64
export _root_.UInt64 (intCast intCast_neg intCast_ofNat natCast ofNat_mod_size')
end Omega.UInt64
namespace Omega.UInt8
export _root_.UInt8 (intCast intCast_neg intCast_ofNat natCast ofNat_mod_size')
end Omega.UInt8
namespace Omega.USize
export _root_.USize (intCast intCast_neg intCast_ofNat natCast)
end Omega.USize
