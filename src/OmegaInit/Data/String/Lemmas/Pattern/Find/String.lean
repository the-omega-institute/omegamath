module
public import Init.Data.String.Lemmas.Pattern.Find.String
public import OmegaInit.Data.String.Search

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (contains_slice_eq_false_iff contains_slice_iff contains_string_eq_false_iff contains_string_eq_internal contains_string_iff)
end Omega.String
namespace Omega.String.Slice
export _root_.String.Slice (contains_slice_eq_false_iff contains_slice_iff contains_string_eq_false_iff contains_string_iff)
end Omega.String.Slice
