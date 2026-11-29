module
public import Init.Data.Float.Model.Unpacked.Operations.Sqrt
public import OmegaInit.Data.Float.Model.Unpacked.Round
public import OmegaInit.Data.Nat.Sqrt.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Float.Model.UnpackedFloat.sqrt.match_1 Float.Model.UnpackedFloat.sqrt.match_3)
end Omega
namespace Omega.Float.Model.UnpackedFloat
export _root_.Float.Model.UnpackedFloat (sqrt sqrtCore)
end Omega.Float.Model.UnpackedFloat
