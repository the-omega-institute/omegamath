module
public import Init.Data.String.Lemmas.FindPos
public import OmegaInit.Data.String.FindPos

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.Pos.prev.congr_simp String.Pos.prev.eq_1 String.Slice.Pos.prev.congr_simp String.Slice.Pos.prev.eq_1 String.Slice.Pos.prev?.eq_1 String.Slice.posGE.congr_simp String.Slice.posGT.congr_simp String.Slice.posLE.induct_unfolding String.Slice.posLT.congr_simp String.posGE.congr_simp String.posGT.congr_simp String.posLT.congr_simp)
end Omega
namespace Omega.String
export _root_.String (le_offset_posGE le_posLE_iff le_posLT_iff lt_offset_posGT lt_posGE_iff lt_posGT_iff next_eq_posGT offset_posGE_eq_self_iff offset_posLE_eq_self_iff offset_posLE_le offset_posLT_lt posGE_eq_iff posGE_eq_pos posGE_eq_posGE_toSlice posGE_inc posGE_le_iff posGE_toSlice posGT_eq_iff posGT_eq_next posGT_eq_posGE posGT_eq_posGT_toSlice posGT_le_iff posGT_toSlice posLE_dec posLE_eq_iff posLE_eq_pos posLE_eq_posLE_toSlice posLE_lt_iff posLE_toSlice posLT_eq_iff posLT_eq_posLE posLT_eq_posLT_toSlice posLT_eq_prev posLT_lt_iff posLT_toSlice pos_eq_posGE pos_eq_posLE)
end Omega.String
namespace Omega.String.Pos
export _root_.String.Pos (le_prev_iff_lt next_prev ofSliceFrom_prev ofSliceTo_prev ofSlice_prev ofToSlice_prev posGE_offset posGT_offset posLE_offset posLT_offset prev?_eq_dif prev?_eq_dite prev?_eq_none prev?_eq_none_iff prev?_eq_prev?_toSlice prev?_eq_some_prev prev?_startPos prev?_toSlice prev_eq_iff prev_eq_posLT prev_le prev_lt prev_lt_iff_le prev_ne_endPos prev_next prev_ofSliceTo prev_ofToSlice prev_toSlice prevn_add_one prevn_eq_prevn_toSlice prevn_le prevn_startPos prevn_toSlice prevn_zero toSlice_prev toSlice_prevn)
end Omega.String.Pos
namespace Omega.String.Slice
export _root_.String.Slice (le_offset_posGE le_posLE_iff le_posLT_iff lt_offset_posGT lt_posGE_iff lt_posGT_iff offset_posGE_eq_self_iff offset_posLE_eq_self_iff offset_posLE_le offset_posLT_lt posGE_eq_iff posGE_eq_pos posGE_inc posGE_le_iff posGT_eq_iff posGT_eq_next posGT_eq_posGE posGT_le_iff posLE_dec posLE_eq_iff posLE_eq_pos posLE_lt_iff posLT_eq_iff posLT_eq_posLE posLT_eq_prev posLT_lt_iff pos_eq_posGE pos_eq_posLE)
end Omega.String.Slice
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (le_prev_iff_lt next_eq_posGT next_prev ofSliceFrom_prev ofSliceTo_prev ofSlice_prev posGE_offset posGT_offset posLE_offset posLT_offset prev?_eq_dif prev?_eq_dite prev?_eq_none prev?_eq_none_iff prev?_eq_some_prev prev?_startPos prev_eq_iff prev_eq_posLT prev_le prev_lt prev_lt_iff_le prev_ne_endPos prev_next prev_ofSliceTo prevn_add_one prevn_le prevn_startPos prevn_zero)
end Omega.String.Slice.Pos
