module
public import Init.Data.String.Termination
public import OmegaInit.Data.String.FindPos
public import OmegaInit.Data.String.Lemmas.Splits

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.Pos.Down.mk.inj String.Pos.Down.mk.noConfusion String.Pos.Down.mk.sizeOf_spec String.Pos.next?.eq_1 String.Pos.prev?.eq_1 String.Slice.Pos.Down.mk.inj String.Slice.Pos.Down.mk.noConfusion String.Slice.Pos.Down.mk.sizeOf_spec String.Slice.Pos.next?.eq_1)
end Omega
namespace Omega.String.Pos
export _root_.String.Pos (Down down eq_next_of_next?_eq_some eq_prev_of_prev?_eq_some inner_down instWellFoundedRelation instWellFoundedRelationDown le_iff_remainingBytes_le lt_iff_remainingBytes_lt lt_next_next map_toSlice_next? map_toSlice_prev? ne_endPos_of_next?_eq_some ne_startPos_of_prev?_eq_some next_induction prev_induction prev_prev_lt remainingBytes remainingBytes_eq remainingBytes_eq_byteDistance remainingBytes_inj remainingBytes_toSlice wellFounded_gt wellFounded_lt)
end Omega.String.Pos
namespace Omega.String.Pos.Down
export _root_.String.Pos.Down (casesOn ctorIdx inner mk noConfusion noConfusionType rec recOn)
end Omega.String.Pos.Down
namespace Omega.String.Pos.Splits
export _root_.String.Pos.Splits (remainingBytes_eq)
end Omega.String.Pos.Splits
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (Down down eq_next_of_next?_eq_some eq_prev_of_prev?_eq_some inner_down instWellFoundedRelation instWellFoundedRelationDown le_iff_remainingBytes_le lt_iff_remainingBytes_lt lt_next_next ne_endPos_of_next?_eq_some ne_startPos_of_prev?_eq_some next_induction prev_induction prev_prev_lt remainingBytes remainingBytes_copy remainingBytes_eq remainingBytes_eq_byteDistance remainingBytes_inj wellFounded_gt wellFounded_lt)
end Omega.String.Slice.Pos
namespace Omega.String.Slice.Pos.Down
export _root_.String.Slice.Pos.Down (casesOn ctorIdx inner mk noConfusion noConfusionType rec recOn)
end Omega.String.Slice.Pos.Down
namespace Omega.String.Slice.Pos.Splits
export _root_.String.Slice.Pos.Splits (remainingBytes_eq)
end Omega.String.Slice.Pos.Splits
