module
public import Init.Data.String.Lemmas.Pattern.Find.Basic
public import OmegaInit.Data.String.Lemmas.Pattern.Basic
public import OmegaInit.Data.String.Search
public import OmegaInit.Data.String.Slice

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.findSome?.match_1.congr_eq_1 List.findSome?.match_1.congr_eq_2)
end Omega
namespace Omega.String
export _root_.String (contains_eq_contains_toSlice find?_eq_find?_toSlice)
end Omega.String
namespace Omega.String.Pos
export _root_.String.Pos (find?_eq_find?_toSlice)
end Omega.String.Pos
namespace Omega.String.Slice
export _root_.String.Slice (find?_eq_none_iff isSome_find?)
end Omega.String.Slice
namespace Omega.String.Slice.Pattern.Model
export _root_.String.Slice.Pattern.Model (contains_eq_false_iff contains_eq_true_iff find?_eq_none_iff find?_eq_some_iff posFind?_eq_none_iff posFind?_eq_some_iff)
end Omega.String.Slice.Pattern.Model
namespace Omega.String.Slice.Pattern.Model.LawfulToForwardSearcherModel
export _root_.String.Slice.Pattern.Model.LawfulToForwardSearcherModel (congr_simp)
end Omega.String.Slice.Pattern.Model.LawfulToForwardSearcherModel
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (find?_eq_find?_sliceFrom)
end Omega.String.Slice.Pos
