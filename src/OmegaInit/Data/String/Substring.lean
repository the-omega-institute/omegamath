module
public import Init.Data.String.Substring
public import OmegaInit.Data.String.Slice

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.pos.congr_simp Substring Substring.atEnd Substring.beq Substring.bsize Substring.isEmpty Substring.next Substring.prev Substring.toString)
end Omega
namespace Omega.Substring.Raw
export _root_.Substring.Raw (all any atEnd beq commonPrefix commonSuffix contains drop dropPrefix? dropRight dropRightWhile dropSuffix? dropWhile extract foldl foldr front get hasBeq isEmpty isNat lt_next next nextn ofSlice posOf prev prev_zero prevn prevn_zero repair sameAs splitOn take takeRight takeRightWhile takeRightWhileAux takeWhile takeWhileAux toNat? toSlice? toString trim trimLeft trimRight)
end Omega.Substring.Raw
namespace Omega.Substring.Raw.Internal
export _root_.Substring.Raw.Internal (allImpl beqImpl dropImpl extractImpl frontImpl getImpl isEmptyImpl prevImpl takeWhileImpl toStringImpl)
end Omega.Substring.Raw.Internal
