module
public import Init.Data.String.Termination
public import OmegaInit.Data.String.FindPos

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (Down down inner_down instWellFoundedRelation instWellFoundedRelationDown wellFounded_gt wellFounded_lt)
end Omega.String.Slice.Pos
namespace Omega.String.Slice.Pos.Down
export _root_.String.Slice.Pos.Down (casesOn inner mk rec recOn)
end Omega.String.Slice.Pos.Down
