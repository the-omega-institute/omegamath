module
public import Init.Data.Float.Model.Unpacked.Operations.Fma
public import OmegaInit.Data.Float.Model.Unpacked.Round

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Float.Model.UnpackedFloat.fma.match_1 Float.Model.UnpackedFloat.fma.match_3)
end Omega
namespace Omega.Float.Model.UnpackedFloat
export _root_.Float.Model.UnpackedFloat (fma)
end Omega.Float.Model.UnpackedFloat
