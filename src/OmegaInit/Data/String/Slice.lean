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
export _root_ (String.Slice.SplitInclusiveIterator.atEnd.elim String.Slice.SplitInclusiveIterator.instIteratorId.eq_1 String.Slice.SplitInclusiveIterator.instIteratorId.match_1 String.Slice.SplitInclusiveIterator.instIteratorId.match_3 String.Slice.SplitInclusiveIterator.operating.elim String.Slice.SplitInclusiveIterator.operating.inj String.Slice.SplitInclusiveIterator.operating.noConfusion String.Slice.SplitIterator.atEnd.elim String.Slice.SplitIterator.instIteratorIdSubslice.eq_1 String.Slice.SplitIterator.instIteratorIdSubslice.match_1 String.Slice.SplitIterator.instIteratorIdSubslice.match_3 String.Slice.SplitIterator.instIteratorIdSubslice.match_5 String.Slice.SplitIterator.operating.elim String.Slice.SplitIterator.operating.inj String.Slice.SplitIterator.operating.noConfusion String.Slice.instInhabitedSplitInclusiveIterator.default String.Slice.instInhabitedSplitIterator.default String.Slice.lines.lineMap)
end Omega
namespace Omega.String.Slice
export _root_.String.Slice (SplitInclusiveIterator SplitIterator all any back back? beq contains drop dropEnd dropEndWhile dropPrefix dropPrefix? dropSuffix dropSuffix? dropWhile endsWith eqIgnoreAsciiCase find find? front front? hash instBEq instDecidableLE instDecidableLt instHAppend instHashable instInhabitedSplitInclusiveIterator instInhabitedSplitIterator instLE instLT instOrd instToFormat instToString intercalate isInt isNat join lines replace revAll revFind? skipPrefix? skipPrefixWhile skipSuffix? skipSuffixWhile split splitInclusive splitToSubslice startsWith take takeEnd takeEndWhile takeWhile toInt! toInt? toName toNat! toNat? toString toStringToString_eq toString_eq trimAscii trimAsciiEnd trimAsciiStart)
end Omega.String.Slice
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (revSkip? revSkipWhile skip? skipWhile)
end Omega.String.Slice.Pos
namespace Omega.String.Slice.SplitInclusiveIterator
export _root_.String.Slice.SplitInclusiveIterator (atEnd casesOn ctorElim ctorElimType ctorIdx instFiniteIdOfSearchStep instIteratorId noConfusion noConfusionType operating rec recOn)
end Omega.String.Slice.SplitInclusiveIterator
namespace Omega.String.Slice.SplitIterator
export _root_.String.Slice.SplitIterator (PlausibleStep atEnd casesOn ctorElim ctorElimType ctorIdx instFiniteIdSubsliceOfSearchStep instIteratorIdSubslice noConfusion noConfusionType operating rec recOn)
end Omega.String.Slice.SplitIterator
namespace Omega.String.Slice.SplitIterator.PlausibleStep
export _root_.String.Slice.SplitIterator.PlausibleStep (casesOn ctorIdx noConfusion noConfusionType rec recOn)
end Omega.String.Slice.SplitIterator.PlausibleStep
