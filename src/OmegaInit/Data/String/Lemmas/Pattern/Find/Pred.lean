module
public import Init.Data.String.Lemmas.Pattern.Find.Pred
public import OmegaInit.Data.String.Lemmas.Splits
public import OmegaInit.Data.String.Search
public import OmegaInit.Data.String.Slice

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (contains_bool_eq contains_prop_eq contains_prop_eq_contains_decide find?_bool_eq_some_iff find?_bool_eq_some_iff_splits find?_prop_eq_find?_decide find?_prop_eq_some_iff find?_prop_eq_some_iff_splits)
end Omega.String
namespace Omega.String.Pos
export _root_.String.Pos (find?_bool_eq_none_iff find?_bool_eq_none_iff_of_splits find?_bool_eq_some_iff find?_bool_eq_some_iff_splits find?_prop_eq_find?_decide find?_prop_eq_none_iff find?_prop_eq_none_iff_of_splits find?_prop_eq_some_iff find?_prop_eq_some_iff_splits)
end Omega.String.Pos
namespace Omega.String.Slice
export _root_.String.Slice (contains_bool_eq contains_prop_eq find?_bool_eq_some_iff find?_bool_eq_some_iff_splits find?_prop_eq_some_iff find?_prop_eq_some_iff_splits)
end Omega.String.Slice
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (find?_bool_eq_none_iff find?_bool_eq_none_iff_of_splits find?_bool_eq_some_iff find?_bool_eq_some_iff_splits find?_prop_eq_none_iff find?_prop_eq_none_iff_of_splits find?_prop_eq_some_iff find?_prop_eq_some_iff_splits)
end Omega.String.Slice.Pos
