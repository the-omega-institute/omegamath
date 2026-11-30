module
public import Init.Data.String.Lemmas.FindPos
public import OmegaInit.Data.String.FindPos

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.Pos.prev.congr_simp String.Slice.Pos.prev.congr_simp String.Slice.posLE.induct_unfolding)
end Omega
namespace Omega.String.Pos
export _root_.String.Pos (next_prev ofToSlice_prev prev?_eq_dite prev?_eq_prev?_toSlice prev_lt prev_ne_endPos prev_toSlice prevn_add_one prevn_eq_prevn_toSlice prevn_toSlice prevn_zero toSlice_prev toSlice_prevn)
end Omega.String.Pos
namespace Omega.String.Slice
export _root_.String.Slice (le_posLE_iff le_posLT_iff offset_posLE_le)
end Omega.String.Slice
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (le_prev_iff_lt next_prev prev?_eq_dite prev?_eq_none prev?_eq_none_iff prev?_eq_some_prev prev_lt prev_lt_iff_le prev_ne_endPos prevn_add_one prevn_zero)
end Omega.String.Slice.Pos
