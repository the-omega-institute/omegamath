module
public import Init.Data.String.Basic
public import OmegaInit.Data.Char.Basic
public import OmegaInit.Data.String.Decode
public import OmegaInit.Data.String.Defs

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ByteArray.utf8Decode?.go ByteArray.utf8Decode?.go.eq_1 ByteArray.utf8Decode?.go.eq_def ByteArray.utf8Decode?.go.match_1 String.Pos.Raw.extract.go₁ String.Pos.Raw.extract.go₁.match_1 String.Pos.Raw.extract.go₂ String.Pos.Raw.extract.match_1 String.Pos.Raw.get?.match_1 String.Pos.Raw.isValidForSlice.eq_def String.Pos.Raw.utf8GetAux.match_1 String.Pos.get.congr_simp String.Pos.get.eq_1 String.Slice.Pos.get.congr_simp String.Slice.Pos.mk.congr_simp String.decodeChar.congr_simp)
end Omega
namespace Omega.ByteArray
export _root_.ByteArray (utf8Decode? utf8Decode?_empty)
end Omega.ByteArray
namespace Omega.ByteArray.IsValidUTF8
export _root_.ByteArray.IsValidUTF8 (isUTF8FirstByte_getElem_zero)
end Omega.ByteArray.IsValidUTF8
namespace Omega.List
export _root_.List (isUTF8FirstByte_getElem_utf8Encode_singleton utf8Decode?_utf8Encode)
end Omega.List
namespace Omega.String
export _root_.String (append_empty copy_toSlice decLE decidableLT decodeChar empty_append endPos_toSlice eq_singleton_append ext extract get_startPos head_toList instDecidableIsValidForSlice instLE instLT isSome_utf8DecodeChar?_zero le ofList_append ofList_inj ofList_injective ofList_toList rawEndPos_toSlice startPos_eq_endPos_iff toList toList_append toList_empty toList_eq_nil_iff toList_inj toList_injective toList_ofList toList_push toList_singleton utf8ByteSize_singleton)
end Omega.String
namespace Omega.String.Internal
export _root_.String.Internal (toArray toArray_empty)
end Omega.String.Internal
namespace Omega.String.Pos
export _root_.String.Pos (get isValidUTF8_extract ofCopy ofToSlice ofToSlice_toSlice offset_ofCopy offset_ofToSlice offset_toSlice toSlice)
end Omega.String.Pos
namespace Omega.String.Pos.Raw
export _root_.String.Pos.Raw (atEnd extract get isValidForSlice isValidForSlice_eq_true_iff isValidForSlice_iff_isSome_utf8DecodeChar? isValidForSlice_iff_isUTF8FirstByte isValidForSlice_sliceFrom isValidForSlice_sliceTo isValidForSlice_toSlice_iff isValid_copy_iff isValid_iff_isSome_utf8DecodeChar? isValid_iff_isUTF8FirstByte isValid_singleton lt_next next utf8GetAux)
end Omega.String.Pos.Raw
namespace Omega.String.Pos.Raw.IsValid
export _root_.String.Pos.Raw.IsValid (append_left append_right isValidUTF8_extract_utf8ByteSize toSlice)
end Omega.String.Pos.Raw.IsValid
namespace Omega.String.Pos.Raw.IsValidForSlice
export _root_.String.Pos.Raw.IsValidForSlice (ofSlice)
end Omega.String.Pos.Raw.IsValidForSlice
namespace Omega.String.Slice
export _root_.String.Slice (copy copy_eq_copy_sliceTo endPos_copy getUTF8Byte_copy getUTF8Byte_eq_getUTF8Byte_copy pos pos! rawEndPos_copy rawEndPos_sliceTo sliceFrom sliceTo startPos_copy toByteArray_copy utf8ByteSize_copy utf8ByteSize_copy_eq_sub utf8ByteSize_sliceFrom utf8ByteSize_sliceTo)
end Omega.String.Slice
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (copy copy_eq_append_get get get_copy get_eq_get_ofSliceFrom get_eq_utf8DecodeChar isUTF8FirstByte_byte le_ofSliceFrom lt_next ne_endPos_of_lt next ofCopy_copy ofSliceFrom ofSliceFrom_endPos ofSliceFrom_inj ofSliceFrom_lt_ofSliceFrom_iff ofSliceFrom_startPos ofSliceTo offset_copy offset_next offset_ofSliceFrom offset_str offset_str_le_offset_endExclusive str utf8ByteSize_byte)
end Omega.String.Slice.Pos
