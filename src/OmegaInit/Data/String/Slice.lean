module
public import Init.Data.String.Slice
public import OmegaInit.Data.Iterators.Combinators.FilterMap
public import OmegaInit.Data.Ord.Basic
public import OmegaInit.Data.String.Basic
public import OmegaInit.Data.String.Iter.Basic
public import OmegaInit.Data.String.Iterate
public import OmegaInit.Data.String.Pattern
public import OmegaInit.Data.String.Subslice
public import OmegaInit.Data.String.ToSlice

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.Slice.SplitInclusiveIterator.instIteratorId.match_1 String.Slice.SplitInclusiveIterator.instIteratorId.match_3 String.Slice.SplitIterator.instIteratorIdSubslice.match_1 String.Slice.SplitIterator.instIteratorIdSubslice.match_3 String.Slice.SplitIterator.instIteratorIdSubslice.match_5 String.Slice.lines.lineMap)
end Omega
namespace Omega.String.Slice
export _root_.String.Slice (SplitInclusiveIterator SplitIterator all back back? beq contains dropPrefix? dropSuffix? find find? front front? hash instBEq instHAppend instHashable intercalate isInt isNat join lines replace revFind? skipPrefix? skipPrefixWhile skipSuffix? split splitInclusive splitToSubslice toInt! toInt? toNat! toNat?)
end Omega.String.Slice
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (revSkip? skip? skipWhile)
end Omega.String.Slice.Pos
namespace Omega.String.Slice.SplitInclusiveIterator
export _root_.String.Slice.SplitInclusiveIterator (atEnd casesOn instIteratorId operating rec recOn)
end Omega.String.Slice.SplitInclusiveIterator
namespace Omega.String.Slice.SplitIterator
export _root_.String.Slice.SplitIterator (PlausibleStep atEnd casesOn instIteratorIdSubslice operating rec recOn)
end Omega.String.Slice.SplitIterator
namespace Omega.String.Slice.SplitIterator.PlausibleStep
export _root_.String.Slice.SplitIterator.PlausibleStep (casesOn ctorIdx noConfusion noConfusionType rec recOn)
end Omega.String.Slice.SplitIterator.PlausibleStep
