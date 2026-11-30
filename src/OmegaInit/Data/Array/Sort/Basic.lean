module
public import Init.Data.Array.Sort.Basic
public import OmegaInit.Data.Array.Subarray.Split
public import OmegaInit.Data.Slice.Array

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Subarray.mergeSort)
end Omega
namespace Omega.Array
export _root_.Array (mergeSort)
end Omega.Array
