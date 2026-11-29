module
public import Init.Data.String.Slice
public import OmegaInit.Data.String.Basic
public import OmegaInit.Data.String.Pattern

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String.Slice
export _root_.String.Slice (back back? beq front front? hash instBEq instHAppend instHashable intercalate join skipPrefix? skipSuffix?)
end Omega.String.Slice
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (revSkip? skip?)
end Omega.String.Slice.Pos
namespace Omega.String.Slice.SplitIterator
export _root_.String.Slice.SplitIterator (PlausibleStep)
end Omega.String.Slice.SplitIterator
namespace Omega.String.Slice.SplitIterator.PlausibleStep
export _root_.String.Slice.SplitIterator.PlausibleStep (casesOn ctorIdx noConfusion noConfusionType rec recOn)
end Omega.String.Slice.SplitIterator.PlausibleStep
