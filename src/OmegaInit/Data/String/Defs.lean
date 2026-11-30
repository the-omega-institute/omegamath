module
public import Init.Data.String.Defs
public import OmegaInit.Data.String.PosRaw

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.Pos.mk.noConfusion String.Slice.Pos.mk.noConfusion String.Slice.instDecidableEqPos.decEq String.Slice.instDecidableEqPos.decEq.match_1 String.Slice.mk.inj String.Slice.mk.noConfusion String.instDecidableEqPos.decEq String.instDecidableEqPos.decEq.match_1 String.utf8EncodeChar.eq_def String.utf8EncodeChar.fun_cases_unfolding instAppendString)
end Omega
namespace Omega.ByteArray
export _root_.ByteArray (isValidUTF8_empty isValidUTF8_utf8Encode)
end Omega.ByteArray
namespace Omega.ByteArray.IsValidUTF8
export _root_.ByteArray.IsValidUTF8 (append)
end Omega.ByteArray.IsValidUTF8
namespace Omega.List
export _root_.List (utf8Encode_append utf8Encode_cons utf8Encode_nil utf8Encode_singleton)
end Omega.List
namespace Omega.String
export _root_.String (Pos Slice append append_assoc append_left_inj append_right_inj append_singleton byteIdx_rawEndPos endPos exists_eq_ofList fromUTF8 instAssociativeHAppend instDecidableEqPos instDecidableIsAtEnd instDecidableIsAtEnd_1 instDecidableLePos instDecidableLePos_1 instDecidableLtPos instDecidableLtPos_1 instHAddRawSlice instInhabitedPos_1 instInhabitedSlice instLEPos instLEPos_1 instLTPos instLTPos_1 intercalate isEmpty join offset_endPos offset_startPos pushn pushn_eq_repeat_push rawEndPos_eq_zero_iff singleton_eq_ofList size_toByteArray startPos toByteArray_append toByteArray_empty toByteArray_inj toByteArray_ofList toByteArray_push toByteArray_singleton toSlice toUTF8 toUTF8_eq_toByteArray utf8ByteSize_append utf8ByteSize_empty utf8ByteSize_eq_zero_iff)
end Omega.String
namespace Omega.String.Pos
export _root_.String.Pos (IsAtEnd casesOn ext ext_iff isAtEnd_iff isValid le_iff le_refl lt_iff lt_trans mk noConfusion noConfusionType offset rec recOn)
end Omega.String.Pos
namespace Omega.String.Pos.Raw
export _root_.String.Pos.Raw (IsValid IsValidForSlice isValidForSlice_rawEndPos isValid_iff_isValidUTF8_extract_zero isValid_of_eq_rawEndPos isValid_rawEndPos isValid_zero offsetBy_sliceRawEndPos_left)
end Omega.String.Pos.Raw
namespace Omega.String.Pos.Raw.IsValid
export _root_.String.Pos.Raw.IsValid (casesOn isValidUTF8_extract_zero le_rawEndPos le_utf8ByteSize rec recOn)
end Omega.String.Pos.Raw.IsValid
namespace Omega.String.Pos.Raw.IsValidForSlice
export _root_.String.Pos.Raw.IsValidForSlice (casesOn isValid_offsetBy le_rawEndPos le_utf8ByteSize mk rec recOn)
end Omega.String.Pos.Raw.IsValidForSlice
namespace Omega.String.Slice
export _root_.String.Slice (Pos byteIdx_rawEndPos casesOn endExclusive endPos getUTF8Byte instDecidableEqPos isEmpty mk noConfusion noConfusionType offset_endPos offset_startInclusive_add_self offset_startPos rawEndPos rec recOn startInclusive startInclusive_le_endExclusive startPos str utf8ByteSize utf8ByteSize_eq)
end Omega.String.Slice
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (IsAtEnd byte casesOn ext ext_iff isAtEnd_iff isValidForSlice le_iff le_refl lt_iff lt_trans mk noConfusion noConfusionType offset rec recOn)
end Omega.String.Slice.Pos
