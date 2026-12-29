module
public import Init.Data.String.Iterate
public import OmegaInit.Data.Iterators.Combinators.FilterMap
public import OmegaInit.Data.Iterators.Consumers.Loop
public import OmegaInit.Data.Nat.Lemmas
public import OmegaInit.Data.String.Basic
public import OmegaInit.Data.String.FindPos
public import OmegaInit.PropLemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (InvImage.eq_1 Nat.lt_wfRel.eq_1 String.Slice.ByteIterator.instIteratorUInt8OfPure.match_1 String.Slice.ByteIterator.instIteratorUInt8OfPure.match_3 String.Slice.ByteIterator.mk.inj String.Slice.ByteIterator.mk.noConfusion String.Slice.ByteIterator.mk.sizeOf_spec String.Slice.PosIterator.instIteratorSubtypePosNeEndPosOfPure.match_1 String.Slice.PosIterator.instIteratorSubtypePosNeEndPosOfPure.match_3 String.Slice.PosIterator.mk.inj String.Slice.PosIterator.mk.noConfusion String.Slice.PosIterator.mk.sizeOf_spec String.Slice.RevByteIterator.instIteratorUInt8OfPure.match_1 String.Slice.RevByteIterator.instIteratorUInt8OfPure.match_3 String.Slice.RevByteIterator.mk.inj String.Slice.RevByteIterator.mk.noConfusion String.Slice.RevByteIterator.mk.sizeOf_spec String.Slice.RevPosIterator.instIteratorSubtypePosNeEndPosOfPure.match_1 String.Slice.RevPosIterator.instIteratorSubtypePosNeEndPosOfPure.match_3 String.Slice.RevPosIterator.mk.inj String.Slice.RevPosIterator.mk.noConfusion String.Slice.RevPosIterator.mk.sizeOf_spec String.Slice.chars.match_1 String.Slice.instInhabitedByteIterator.default String.Slice.instInhabitedPosIterator.default String.Slice.instInhabitedRevPosIterator.default)
end Omega
namespace Omega.String
export _root_.String (byteIterator chars foldl foldr instForInCharOfMonad positions positionsFrom revBytes revChars revPositions revPositionsFrom)
end Omega.String
namespace Omega.String.Internal
export _root_.String.Internal (foldlImpl ofToSliceWithProof)
end Omega.String.Internal
namespace Omega.String.Slice
export _root_.String.Slice (ByteIterator PosIterator RevByteIterator RevPosIterator bytes chars foldl foldr instInhabitedByteIterator instInhabitedPosIterator instInhabitedRevByteIterator instInhabitedRevPosIterator length positions positionsFrom revBytes revChars revPositions revPositionsFrom)
end Omega.String.Slice
namespace Omega.String.Slice.ByteIterator
export _root_.String.Slice.ByteIterator (casesOn ctorIdx instFiniteUInt8 instIteratorLoopUInt8OfMonad instIteratorUInt8OfPure mk noConfusion noConfusionType offset rec recOn s)
end Omega.String.Slice.ByteIterator
namespace Omega.String.Slice.PosIterator
export _root_.String.Slice.PosIterator (casesOn ctorIdx currPos instFiniteSubtypePosNeEndPos instIteratorLoopSubtypePosNeEndPosOfMonad instIteratorSubtypePosNeEndPosOfPure mk noConfusion noConfusionType rec recOn)
end Omega.String.Slice.PosIterator
namespace Omega.String.Slice.RevByteIterator
export _root_.String.Slice.RevByteIterator (casesOn ctorIdx hinv instFiniteUInt8 instForInCharOfMonad instIteratorLoopUInt8OfMonad instIteratorUInt8OfPure mk noConfusion noConfusionType offset rec recOn s)
end Omega.String.Slice.RevByteIterator
namespace Omega.String.Slice.RevPosIterator
export _root_.String.Slice.RevPosIterator (casesOn ctorIdx currPos instFiniteSubtypePosNeEndPos instIteratorLoopSubtypePosNeEndPosOfMonad instIteratorSubtypePosNeEndPosOfPure mk noConfusion noConfusionType rec recOn)
end Omega.String.Slice.RevPosIterator
