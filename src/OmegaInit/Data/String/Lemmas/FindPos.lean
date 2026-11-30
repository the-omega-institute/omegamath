module
public import Init.Data.String.Lemmas.FindPos
public import OmegaInit.Data.String.FindPos

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.Pos.prev.congr_simp String.Slice.Pos.prev.congr_simp String.Slice.posLE.induct_unfolding String.Slice.posLT.congr_simp)
end Omega
namespace Omega.String
export _root_.String (le_posLE_iff posLE_lt_iff posLT_eq_posLE posLT_lt_iff)
end Omega.String
namespace Omega.String.Pos
export _root_.String.Pos (next_prev ofToSlice_prev posLT_offset prev?_eq_dite prev?_eq_prev?_toSlice prev_eq_posLT prev_lt prev_lt_iff_le prev_ne_endPos prev_ofToSlice prev_toSlice prevn_add_one prevn_eq_prevn_toSlice prevn_toSlice prevn_zero toSlice_prev toSlice_prevn)
end Omega.String.Pos
namespace Omega.String.Slice
export _root_.String.Slice (le_offset_posGE le_posLE_iff le_posLT_iff lt_offset_posGT lt_posGE_iff lt_posGT_iff offset_posLE_le offset_posLT_lt posGE_le_iff posGT_eq_posGE posLT_eq_iff posLT_eq_posLE)
end Omega.String.Slice
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (le_prev_iff_lt next_prev ofSliceTo_prev posLT_offset prev?_eq_dite prev?_eq_none prev?_eq_none_iff prev?_eq_some_prev prev_eq_iff prev_eq_posLT prev_le prev_lt prev_lt_iff_le prev_ne_endPos prevn_add_one prevn_zero)
end Omega.String.Slice.Pos
