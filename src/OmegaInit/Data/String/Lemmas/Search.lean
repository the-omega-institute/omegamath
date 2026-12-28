module
public import Init.Data.String.Lemmas.Search
public import OmegaInit.Data.String.Search

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (back?_eq back?_eq_get? back?_toSlice back_eq back_toSlice front?_eq front?_eq_get? front?_toSlice front_eq front_toSlice)
end Omega.String
namespace Omega.String.Pos
export _root_.String.Pos (le_find)
end Omega.String.Pos
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (le_find)
end Omega.String.Slice.Pos
