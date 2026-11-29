module
public import Init.Data.Float.Model.Unpacked.Operations.ToNat
public import OmegaInit.Data.Float.Model.Unpacked.Round
public import OmegaInit.Data.SInt.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Float.Model.UnpackedFloat.roundToInt.match_1 Float.Model.UnpackedFloat.roundToInt.match_3 Float.Model.UnpackedFloat.toInt.match_1)
end Omega
namespace Omega.Float.Model.UnpackedFloat
export _root_.Float.Model.UnpackedFloat (roundToInt toISize toInt toInt16 toInt32 toInt64 toInt8 toUInt16 toUInt32 toUInt64 toUInt8 toUSize)
end Omega.Float.Model.UnpackedFloat
