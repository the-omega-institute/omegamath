module
public import Init.Data.String.FindPos
public import OmegaInit.Data.String.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.Slice.posLE.eq_def)
end Omega
namespace Omega.String
export _root_.String (posGE posGT posLE posLT)
end Omega.String
namespace Omega.String.Pos
export _root_.String.Pos (prev prev? prevn)
end Omega.String.Pos
namespace Omega.String.Slice
export _root_.String.Slice (posGE posGT posLE posLT)
end Omega.String.Slice
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (prev prev? prevn)
end Omega.String.Slice.Pos
