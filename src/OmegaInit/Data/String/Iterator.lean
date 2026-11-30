module
public import Init.Data.String.Iterator
public import OmegaInit.Data.String.Modify

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.Iterator.curr String.Iterator.hasNext String.Iterator.next String.Legacy.Iterator.mk.inj String.Legacy.Iterator.mk.noConfusion String.Legacy.Iterator.mk.sizeOf_spec String.Legacy.instDecidableEqIterator.decEq String.Legacy.instInhabitedIterator.default String.Pos.Raw.atEnd.eq_1 String.rawEndPos.eq_1 Substring.toIterator instReprIterator instReprIterator.match_1 instToStringIterator)
end Omega
namespace Omega.String
export _root_.String (Iterator iter mkIterator)
end Omega.String
namespace Omega.String.Legacy
export _root_.String.Legacy (Iterator instDecidableEqIterator instInhabitedIterator instSizeOfIterator iter mkIterator)
end Omega.String.Legacy
namespace Omega.String.Legacy.Iterator
export _root_.String.Legacy.Iterator (atEnd casesOn ctorIdx curr curr' extract find foldUntil forward hasNext hasPrev i mk next next' nextn noConfusion noConfusionType pos prev prevn rec recOn remainingBytes remainingToString s setCurr sizeOf_eq sizeOf_next_lt_of_atEnd sizeOf_next_lt_of_hasNext toEnd toString)
end Omega.String.Legacy.Iterator
namespace Omega.Substring.Raw
export _root_.Substring.Raw (toLegacyIterator)
end Omega.Substring.Raw
