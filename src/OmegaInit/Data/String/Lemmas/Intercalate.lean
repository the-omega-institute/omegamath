module
public import Init.Data.String.Lemmas.Intercalate
public import OmegaInit.Data.String.Defs
public import OmegaInit.Data.String.Slice

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (appendSlice_eq intercalate_append_of_ne_nil intercalate_cons_append intercalate_cons_cons intercalate_cons_of_ne_nil intercalate_nil intercalate_singleton join_append join_cons join_eq_foldl join_nil toList_intercalate toList_join)
end Omega.String
namespace Omega.String.Slice
export _root_.String.Slice (intercalate_eq join_eq)
end Omega.String.Slice
