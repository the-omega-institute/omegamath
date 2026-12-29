module
public import Init.Data.String.Lemmas.Modify
public import OmegaInit.Data.String.Modify

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (map_eq_empty map_eq_internal map_id map_map toList_map toList_mapAux)
end Omega.String
namespace Omega.String.Pos.Splits
export _root_.String.Pos.Splits (pastModify pastSet)
end Omega.String.Pos.Splits
