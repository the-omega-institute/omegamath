module
public import Init.Data.String.Pattern.String
public import OmegaInit.Data.String.FindPos
public import OmegaInit.Data.String.Pattern.Basic
public import OmegaInit.Data.Vector.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String.Slice.Pattern.BackwardSliceSearcher
export _root_.String.Slice.Pattern.BackwardSliceSearcher (endsWith instBackwardPattern instBackwardPattern_1 skipSuffix?)
end Omega.String.Slice.Pattern.BackwardSliceSearcher
namespace Omega.String.Slice.Pattern.ForwardSliceSearcher
export _root_.String.Slice.Pattern.ForwardSliceSearcher (instForwardPattern instForwardPattern_1 skipPrefix? startsWith)
end Omega.String.Slice.Pattern.ForwardSliceSearcher
