module
public import Init.Data.String.Lemmas.TakeDrop
public import OmegaInit.Data.String.TakeDrop

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (dropEnd_toSlice drop_toSlice takeEnd_toSlice take_toSlice toList_copy_drop toList_copy_dropEnd toList_copy_take toList_copy_takeEnd)
end Omega.String
namespace Omega.String.Slice
export _root_.String.Slice (dropEnd_eq_sliceTo drop_eq_sliceFrom takeEnd_eq_sliceFrom take_eq_sliceTo toList_copy_drop toList_copy_dropEnd toList_copy_take toList_copy_takeEnd)
end Omega.String.Slice
