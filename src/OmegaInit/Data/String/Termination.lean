module
public import Init.Data.String.Termination
public import OmegaInit.Data.String.FindPos
public import OmegaInit.Data.String.Lemmas.Splits

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String.Pos
export _root_.String.Pos (instWellFoundedRelation lt_iff_remainingBytes_lt remainingBytes remainingBytes_eq remainingBytes_eq_byteDistance remainingBytes_toSlice wellFounded_gt)
end Omega.String.Pos
namespace Omega.String.Pos.Splits
export _root_.String.Pos.Splits (remainingBytes_eq)
end Omega.String.Pos.Splits
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (Down down inner_down instWellFoundedRelation instWellFoundedRelationDown lt_iff_remainingBytes_lt remainingBytes remainingBytes_eq remainingBytes_eq_byteDistance wellFounded_gt wellFounded_lt)
end Omega.String.Slice.Pos
namespace Omega.String.Slice.Pos.Down
export _root_.String.Slice.Pos.Down (casesOn inner mk rec recOn)
end Omega.String.Slice.Pos.Down
