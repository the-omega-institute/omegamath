module
public import Init.Data.String.Lemmas.Iterate
public import OmegaInit.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.String.Iterate
public import OmegaInit.Data.String.Lemmas.Order
public import OmegaInit.Data.String.Lemmas.Splits

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.Slice.chars.eq_1 String.Slice.revChars.eq_1)
end Omega
namespace Omega.String
export _root_.String (foldl_eq_foldl_toList foldr_eq_foldr_toList forIn_eq_forIn_chars mem_toList_iff_exists_get toList_chars toList_positions toList_positionsFrom toList_revChars toList_revPositions toList_revPositionsFrom)
end Omega.String
namespace Omega.String.Model
export _root_.String.Model (map_get_positionsFrom_of_splits map_get_positionsFrom_startPos map_get_revPositionsFrom_endPos map_get_revPositionsFrom_of_splits mem_positionsFrom mem_positionsFrom_startPos positionsFrom positionsFrom_endPos positionsFrom_eq_cons positionsFrom_eq_map revPositionsFrom revPositionsFrom_eq_cons revPositionsFrom_eq_map revPositionsFrom_startPos)
end Omega.String.Model
namespace Omega.String.Pos.Splits
export _root_.String.Pos.Splits (mem_toList_left_iff mem_toList_right_iff)
end Omega.String.Pos.Splits
namespace Omega.String.Slice
export _root_.String.Slice (foldl_eq_foldl_toList foldr_eq_foldr_toList forIn_eq_forIn_chars mem_toList_copy_iff_exists_get toList_chars toList_positions toList_positionsFrom toList_revChars toList_revPositions toList_revPositionsFrom)
end Omega.String.Slice
namespace Omega.String.Slice.Model
export _root_.String.Slice.Model (map_get_positionsFrom_of_splits map_get_positionsFrom_startPos map_get_revPositionsFrom_endPos map_get_revPositionsFrom_of_splits mem_positionsFrom mem_positionsFrom_startPos positionsFrom positionsFrom_endPos positionsFrom_eq_cons revPositionsFrom revPositionsFrom_eq_cons revPositionsFrom_startPos)
end Omega.String.Slice.Model
namespace Omega.String.Slice.Pos.Splits
export _root_.String.Slice.Pos.Splits (mem_toList_left_iff mem_toList_right_iff)
end Omega.String.Slice.Pos.Splits
