module
public import Init.Data.List.Sort.Basic
public import OmegaInit.Data.List.Basic
public import OmegaInit.Ext

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.List
export _root_.List (merge mergeSort merge_right nil_merge zipIdxLE)
end Omega.List
namespace Omega.List.MergeSort.Internal
export _root_.List.MergeSort.Internal (splitInTwo)
end Omega.List.MergeSort.Internal
