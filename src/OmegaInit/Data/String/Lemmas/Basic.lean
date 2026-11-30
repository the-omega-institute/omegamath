module
public import Init.Data.String.Lemmas.Basic
public import OmegaInit.Data.String.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.Pos.byte.congr_simp String.Slice.mk.congr_simp String.Slice.pos.congr_simp String.pos.congr_simp)
end Omega
namespace Omega.String
export _root_.String (append_eq_empty_iff append_eq_left_iff cast_pos copy_toByteArray_sliceTo empty_eq_iff getUTF8Byte_eq_getUTF8Byte_toSlice ofList_cons push_inj push_ne_empty singleton_append_inj singleton_inj singleton_ne_empty sliceFrom_slice sliceTo_slice)
end Omega.String
namespace Omega.String.Pos
export _root_.String.Pos (byte_toSlice get_ofToSlice nextn_add_one nextn_eq_nextn_toSlice nextn_toSlice nextn_zero startPos_le toSlice_nextn)
end Omega.String.Pos
namespace Omega.String.Pos.Raw
export _root_.String.Pos.Raw (isValidForSlice_zero)
end Omega.String.Pos.Raw
namespace Omega.String.Slice
export _root_.String.Slice (copy_eq_copy_slice ext pos!_eq_pos sliceFrom_eq_self_iff sliceFrom_slice sliceFrom_sliceFrom sliceFrom_sliceTo sliceFrom_startPos sliceTo_endPos sliceTo_eq_self_iff sliceTo_slice sliceTo_sliceFrom sliceTo_sliceTo slice_endPos slice_eq_self_iff slice_startPos toByteArray_copy_slice utf8ByteSize_eq_size_toByteArray_copy)
end Omega.String.Slice
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (cast_toSlice_copy copy_inj nextn_add_one nextn_zero startPos_le)
end Omega.String.Slice.Pos
