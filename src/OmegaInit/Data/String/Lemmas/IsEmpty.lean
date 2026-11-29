module
public import Init.Data.String.Lemmas.IsEmpty
public import OmegaInit.Data.String.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (copy_slice_self isEmpty_eq_utf8ByteSize_beq_zero isEmpty_iff isEmpty_iff_utf8ByteSize_eq_zero isEmpty_slice)
end Omega.String
namespace Omega.String.Slice
export _root_.String.Slice (copy_eq_empty_iff copy_ne_empty_iff copy_sliceFrom_endPos copy_sliceTo_startPos copy_slice_self isEmpty_copy isEmpty_eq isEmpty_iff isEmpty_slice isEmpty_sliceFrom isEmpty_sliceFrom_eq_false_iff isEmpty_sliceTo isEmpty_sliceTo_eq_false_iff startPos_eq_endPos_iff startPos_ne_endPos startPos_ne_endPos_iff)
end Omega.String.Slice
