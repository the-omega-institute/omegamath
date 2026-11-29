module
public import Init.Data.String.Lemmas.IsEmpty
public import OmegaInit.Data.String.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String.Slice
export _root_.String.Slice (isEmpty_eq isEmpty_iff isEmpty_sliceFrom isEmpty_sliceFrom_eq_false_iff isEmpty_sliceTo isEmpty_sliceTo_eq_false_iff startPos_eq_endPos_iff startPos_ne_endPos startPos_ne_endPos_iff)
end Omega.String.Slice
