module
public import Init.Data.String.Lemmas.Order
public import OmegaInit.Data.String.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String.Pos
export _root_.String.Pos (byteIdx_offset_le_utf8ByteSize get_eq_get_ofSlice le_next lt_endPos_iff ne_endPos_of_lt next_le_iff_lt not_endPos_lt ofSlice_ne_endPos ofSlice_next offset_le_rawEndPos)
end Omega.String.Pos
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (byteIdx_offset_le_utf8ByteSize get_eq_get_ofSlice le_next lt_endPos_iff ne_next next_eq_iff next_le_iff_lt next_ne ofSlice_ne_endPos ofSlice_next offset_le_rawEndPos startPos_lt_iff)
end Omega.String.Slice.Pos
