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
export _root_.String.Slice (SplitInclusiveIterator SplitIterator all back back? beq contains drop dropEnd dropEndWhile dropPrefix dropPrefix? dropSuffix dropSuffix? dropWhile endsWith find find? front front? hash instBEq instHAppend instHashable instToFormat instToString intercalate isInt isNat join lines replace revAll revFind? skipPrefix? skipPrefixWhile skipSuffix? skipSuffixWhile split splitInclusive splitToSubslice startsWith take takeEnd takeEndWhile takeWhile toInt! toInt? toNat! toNat? toString trimAscii trimAsciiEnd trimAsciiStart)
end Omega.String.Slice
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (revSkip? revSkipWhile skip? skipWhile)
end Omega.String.Slice.Pos
namespace Omega.String.Slice.SplitInclusiveIterator
export _root_.String.Slice.SplitInclusiveIterator (atEnd casesOn instIteratorId operating rec recOn)
end Omega.String.Slice.SplitInclusiveIterator
namespace Omega.String.Slice.SplitIterator
export _root_.String.Slice.SplitIterator (PlausibleStep atEnd casesOn instFiniteIdSubsliceOfSearchStep instIteratorIdSubslice operating rec recOn)
end Omega.String.Slice.SplitIterator
namespace Omega.String.Slice.SplitIterator.PlausibleStep
export _root_.String.Slice.SplitIterator.PlausibleStep (casesOn ctorIdx noConfusion noConfusionType rec recOn)
end Omega.String.Slice.SplitIterator.PlausibleStep
