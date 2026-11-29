module
public import Init.Data.String.Lemmas.FindPos
public import OmegaInit.Data.String.FindPos

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String.Slice
export _root_.String.Slice (offset_posLE_le)
end Omega.String.Slice
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (prev_lt prev_ne_endPos)
end Omega.String.Slice.Pos
