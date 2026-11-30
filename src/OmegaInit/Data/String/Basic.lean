module
public import Init.Data.String.Basic
public import OmegaInit.Data.Char.Basic
public import OmegaInit.Data.String.Decode
public import OmegaInit.Data.String.Defs

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ByteArray.utf8Decode?.eq_1 ByteArray.utf8Decode?.go ByteArray.utf8Decode?.go.eq_1 ByteArray.utf8Decode?.go.eq_def ByteArray.utf8Decode?.go.match_1 ByteArray.validateUTF8.go ByteArray.validateUTF8.go.eq_def ByteArray.validateUTF8.go.match_1 String.Pos.Raw.extract.go₁ String.Pos.Raw.extract.go₁.match_1 String.Pos.Raw.extract.go₂ String.Pos.Raw.extract.match_1 String.Pos.Raw.get?.match_1 String.Pos.Raw.isValid.eq_def String.Pos.Raw.isValidForSlice.eq_def String.Pos.Raw.utf8GetAux.match_1 String.Pos.cast.congr_simp String.Pos.get.congr_simp String.Pos.get.eq_1 String.Pos.next.congr_simp String.Pos.next.eq_1 String.Slice.Pos.byte.eq_1 String.Slice.Pos.cast.congr_simp String.Slice.Pos.get.congr_simp String.Slice.Pos.mk.congr_simp String.Slice.Pos.next.congr_simp String.Slice.getUTF8Byte.eq_1 String.Slice.slice.congr_simp String.decodeChar.congr_simp String.getUTF8Byte.eq_1 String.slice.congr_simp String.sliceFrom.eq_1 String.sliceTo.eq_1 instDecidableIsValidUTF8)
end Omega
namespace Omega.ByteArray
export _root_.ByteArray (isSome_utf8Decode?Go_eq_validateUTF8Go isSome_utf8Decode?_eq_validateUTF8 isSome_utf8Decode?_iff utf8Decode? utf8Decode?_empty validateUTF8 validateUTF8_eq_true_iff)
end Omega.ByteArray
namespace Omega.ByteArray.IsValidUTF8
export _root_.ByteArray.IsValidUTF8 (isUTF8FirstByte_getElem_zero push)
end Omega.ByteArray.IsValidUTF8
namespace Omega.List
export _root_.List (isUTF8FirstByte_getElem_utf8Encode_singleton utf8Decode?_utf8Encode)
end Omega.List
namespace Omega.String
export _root_.String (append_empty copy_toSlice decLE decidableLT decodeChar empty_append endExclusive_slice endExclusive_sliceFrom endExclusive_sliceTo endPos_toSlice eq_singleton_append ext extract fromUTF8! get_startPos head_toList instDecidableIsValid instDecidableIsValidForSlice instLE instLT isSome_utf8DecodeChar?_zero le ofList_append ofList_inj ofList_injective ofList_toList offset_pos pos rawEndPos_push rawEndPos_sliceTo rawEndPos_toSlice slice sliceFrom sliceTo startInclusive_slice startInclusive_sliceFrom startInclusive_sliceTo startPos_eq_endPos_iff startPos_toSlice toList toList_append toList_empty toList_eq_nil_iff toList_inj toList_injective toList_ofList toList_push toList_singleton utf8ByteSize_push utf8ByteSize_singleton utf8ByteSize_slice utf8ByteSize_sliceFrom utf8ByteSize_sliceTo utf8ByteSize_toSlice)
end Omega.String
namespace Omega.String.Internal
export _root_.String.Internal (toArray toArray_empty)
end Omega.String.Internal
namespace Omega.String.Pos
export _root_.String.Pos (byte byteIdx_lt_utf8ByteSize byteIdx_offset_next cast cast_le_cast_iff cast_rfl copy_toSlice_eq_cast eq_copy_sliceTo_append_get get get? get_eq_get_ofSliceFrom get_eq_get_toSlice get_toSlice isUTF8FirstByte_byte isValidUTF8_extract le_endPos le_ofSlice le_ofSliceFrom le_ofToSlice_iff lt_next next next! next? next_toSlice nextn ofCopy ofSlice ofSliceFrom ofSliceFrom_endPos ofSliceFrom_inj ofSliceFrom_sliceFrom ofSliceTo ofSliceTo_endPos ofSliceTo_lt_ofSliceTo_iff ofSliceTo_sliceTo ofSlice_endPos ofSlice_inj ofSlice_le ofSlice_startPos ofToSlice ofToSlice_inj ofToSlice_le_iff ofToSlice_toSlice offset_add_slice offset_cast offset_next offset_ofCopy offset_ofSlice offset_ofSliceFrom offset_ofSliceTo offset_ofToSlice offset_sliceFrom offset_sliceTo offset_toSlice sliceFrom sliceTo str_toSlice toSlice toSlice_comp_ofToSlice toSlice_inj toSlice_le toSlice_le_toSlice_iff toSlice_lt toSlice_lt_toSlice_iff toSlice_next utf8ByteSize_byte utf8Encode_get_eq_extract)
end Omega.String.Pos
namespace Omega.String.Pos.Raw
export _root_.String.Pos.Raw (atEnd extract get get' isValid isValidForSlice isValidForSlice_eq_true_iff isValidForSlice_iff_exists_append isValidForSlice_iff_isSome_utf8DecodeChar? isValidForSlice_iff_isUTF8FirstByte isValidForSlice_slice isValidForSlice_sliceFrom isValidForSlice_sliceTo isValidForSlice_stringSliceFrom isValidForSlice_stringSliceTo isValidForSlice_toSlice_iff isValidUTF8_extract_iff isValid_copy_iff isValid_eq_true_iff isValid_iff_exists_append isValid_iff_isSome_utf8DecodeChar? isValid_iff_isUTF8FirstByte isValid_iff_isValidUTF8_extract_utf8ByteSize isValid_singleton lt_next next next' prev prev_lt_of_pos substrEq utf8GetAux utf8PrevAux utf8PrevAux_lt_of_pos utf8SetAux)
end Omega.String.Pos.Raw
namespace Omega.String.Pos.Raw.IsValid
export _root_.String.Pos.Raw.IsValid (append_left append_right isValidUTF8_extract_utf8ByteSize toSlice)
end Omega.String.Pos.Raw.IsValid
namespace Omega.String.Pos.Raw.IsValidForSlice
export _root_.String.Pos.Raw.IsValidForSlice (ofSlice)
end Omega.String.Pos.Raw.IsValidForSlice
namespace Omega.String.Slice
export _root_.String.Slice (copy copy_eq_copy_sliceTo endPos_copy getUTF8Byte_copy getUTF8Byte_eq_getUTF8Byte_copy pos pos! rawEndPos_copy rawEndPos_sliceTo slice slice! sliceFrom sliceTo sliceTo_append_sliceFrom startPos_copy toByteArray_copy utf8ByteSize_copy utf8ByteSize_copy_eq_sub utf8ByteSize_slice utf8ByteSize_sliceFrom utf8ByteSize_sliceTo)
end Omega.String.Slice
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (cast cast_cast cast_endPos cast_eq_endPos cast_eq_startPos cast_inj cast_le_cast_iff cast_lt_cast_iff cast_rfl cast_startPos copy copy_eq_append_get copy_eq_copy_sliceTo_append_get get get? get_copy get_eq_get_ofSliceFrom get_eq_utf8DecodeChar isUTF8FirstByte_byte le_endPos le_ofSlice le_ofSliceFrom le_of_not_lt le_trans lt_next ne_endPos_of_lt next next! next? next_le_of_lt nextn ofCopy_copy ofSlice ofSliceFrom ofSliceFrom_endPos ofSliceFrom_inj ofSliceFrom_le_ofSliceFrom_iff ofSliceFrom_lt_ofSliceFrom_iff ofSliceFrom_sliceFrom ofSliceFrom_startPos ofSliceTo ofSliceTo_endPos ofSliceTo_inj ofSliceTo_le ofSliceTo_sliceTo ofSliceTo_startPos ofSlice_endPos ofSlice_inj ofSlice_le ofSlice_lt_ofSlice_iff ofSlice_slice ofSlice_startPos offset_add_slice offset_cast offset_copy offset_next offset_ofSlice offset_ofSliceFrom offset_ofSliceTo offset_slice offset_sliceFrom offset_sliceTo offset_str offset_str_le_offset_endExclusive slice sliceFrom sliceFrom_inj sliceFrom_ofSliceFrom sliceTo sliceTo_inj sliceTo_ofSliceTo str str_endPos str_le_endExclusive toSlice_ofToSlice utf8ByteSize_byte utf8Encode_get_eq_extract)
end Omega.String.Slice.Pos
