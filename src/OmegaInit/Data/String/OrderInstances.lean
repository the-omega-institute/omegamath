module
public import Init.Data.String.OrderInstances
public import OmegaInit.Data.Order.Classes
public import OmegaInit.Data.Order.PackageFactories
public import OmegaInit.Data.String.Defs

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String.Pos
export _root_.String.Pos (instAntisymmLe instLawfulOrderBEq instLawfulOrderLT instLinearOrderPackage instTotalLe instTransLe offset_byteIdx_le_utf8ByteSize)
end Omega.String.Pos
namespace Omega.String.Pos.Raw
export _root_.String.Pos.Raw (instAntisymmLe instLawfulOrderBEq instLawfulOrderLT instLinearOrderPackage instTotalLe instTransLe)
end Omega.String.Pos.Raw
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (instAntisymmLe instLawfulOrderBEq instLawfulOrderLT instLinearOrderPackage instTotalLe instTransLe offset_byteIdx_le_utf8ByteSize)
end Omega.String.Slice.Pos
