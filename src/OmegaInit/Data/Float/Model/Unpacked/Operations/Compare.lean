module
public import Init.Data.Float.Model.Unpacked.Operations.Compare
public import OmegaInit.Data.Float.Model.Unpacked.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Float.Model.UnpackedFloat.compare.match_1)
end Omega
namespace Omega.Float.Model.UnpackedFloat
export _root_.Float.Model.UnpackedFloat (beq compare le lt)
end Omega.Float.Model.UnpackedFloat
