module
public import Init.Data.String.Slice
public import OmegaInit.Data.String.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String.Slice
export _root_.String.Slice (instHAppend intercalate join)
end Omega.String.Slice
namespace Omega.String.Slice.SplitIterator
export _root_.String.Slice.SplitIterator (PlausibleStep)
end Omega.String.Slice.SplitIterator
namespace Omega.String.Slice.SplitIterator.PlausibleStep
export _root_.String.Slice.SplitIterator.PlausibleStep (casesOn ctorIdx noConfusion noConfusionType rec recOn)
end Omega.String.Slice.SplitIterator.PlausibleStep
