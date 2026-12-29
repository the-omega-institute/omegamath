module
public import Init.Data.Float.Model.Unpacked.Operations.Div
public import OmegaInit.Data.Float.Model.Unpacked.Round

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Float.Model.UnpackedFloat.div.match_1 Float.Model.UnpackedFloat.div.match_3)
end Omega
namespace Omega.Float.Model.UnpackedFloat
export _root_.Float.Model.UnpackedFloat (accuracyOfFraction div divCore)
end Omega.Float.Model.UnpackedFloat
