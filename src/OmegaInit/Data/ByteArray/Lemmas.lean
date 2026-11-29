module
public import Init.Data.ByteArray.Lemmas
public import OmegaInit.Data.ByteArray.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.ByteArray
export _root_.ByteArray (fastAppend_eq_copySlice)
end Omega.ByteArray
namespace Omega.List
export _root_.List (toByteArray_append)
end Omega.List
