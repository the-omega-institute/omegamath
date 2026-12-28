module
public import Init.Data.Float.Model.Format.Valid
public import OmegaInit.Data.Float.Model.Unpacked.Pack.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Float.Model.Format
export _root_.Float.Model.Format (Valid)
end Omega.Float.Model.Format
namespace Omega.Float.Model.Format.Valid
export _root_.Float.Model.Format.Valid (casesOn eq_packedNaN mk rec recOn)
end Omega.Float.Model.Format.Valid
