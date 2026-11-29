module
public import Init.Data.Float.Model.Unpacked.Operations.Status
public import OmegaInit.Data.Float.Model.Unpacked.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Float.Model.UnpackedFloat.isFinite.match_1 Float.Model.UnpackedFloat.isInf.match_1 Float.Model.UnpackedFloat.isNaN.match_1)
end Omega
namespace Omega.Float.Model.UnpackedFloat
export _root_.Float.Model.UnpackedFloat (isFinite isInf isNaN)
end Omega.Float.Model.UnpackedFloat
