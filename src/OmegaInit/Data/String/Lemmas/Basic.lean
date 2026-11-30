module
public import Init.Data.String.Lemmas.Basic
public import OmegaInit.Data.String.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.Pos.byte.congr_simp String.Slice.endPos.eq_1 String.Slice.mk.congr_simp String.Slice.pos!.eq_1 String.Slice.pos.congr_simp String.Slice.slice.eq_1 String.Slice.sliceFrom.eq_1 String.Slice.sliceTo.eq_1 String.Slice.startPos.eq_1 String.pos!.eq_1 String.pos.congr_simp String.pos.eq_1)
end Omega
namespace Omega.String
export _root_.String (append_eq_empty_iff append_eq_left_iff append_eq_right_iff cast_pos copy_toByteArray_sliceTo empty_eq_iff empty_ne_singleton getUTF8Byte_eq_getUTF8Byte_toSlice getUTF8Byte_toSlice ofList_cons pos!_eq_pos push_empty push_inj push_ne_empty singleton_append_inj singleton_inj singleton_ne_empty sliceFrom_eq_toSlice_iff sliceFrom_slice sliceFrom_sliceFrom sliceFrom_sliceTo sliceFrom_startPos sliceTo_endPos sliceTo_eq_toSlice_iff sliceTo_slice sliceTo_sliceFrom sliceTo_sliceTo slice_endPos slice_eq_toSlice_iff slice_startPos toByteArray_copy_slice)
end Omega.String
namespace Omega.String.Pos
export _root_.String.Pos (byte_eq_byte_toSlice byte_toSlice get_ofToSlice nextn_add_one nextn_endPos nextn_eq_nextn_toSlice nextn_toSlice nextn_zero startPos_le toSlice_nextn)
end Omega.String.Pos
namespace Omega.String.Pos.Raw
export _root_.String.Pos.Raw (isValidForSlice_zero)
end Omega.String.Pos.Raw
namespace Omega.String.Slice
export _root_.String.Slice (cast_pos copy_eq_copy_slice copy_pos ext pos!_eq_pos sliceFrom_eq_self_iff sliceFrom_slice sliceFrom_sliceFrom sliceFrom_sliceTo sliceFrom_startPos sliceTo_endPos sliceTo_eq_self_iff sliceTo_slice sliceTo_sliceFrom sliceTo_sliceTo slice_endPos slice_eq_self_iff slice_startPos toByteArray_copy_slice utf8ByteSize_eq_size_toByteArray_copy)
end Omega.String.Slice
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (cast_toSlice_copy copy_inj nextn_add_one nextn_endPos nextn_zero sliceFrom_endPos sliceFrom_eq_startPos sliceTo_eq_endPos sliceTo_startPos slice_eq_endPos slice_eq_startPos startPos_le)
end Omega.String.Slice.Pos
