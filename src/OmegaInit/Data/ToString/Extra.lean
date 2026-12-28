module
public import Init.Data.ToString.Extra
public import OmegaInit.Data.Int.Repr
public import OmegaInit.Data.String.Defs

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (instToStringArray instToStringByteArray instToStringInt instToStringList)
end Omega
namespace Omega.List
export _root_.List (toString)
end Omega.List
