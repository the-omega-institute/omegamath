module
public import Init.Data.String.Lemmas.Slice
public import OmegaInit.Data.BEq
public import OmegaInit.Data.String.Slice

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.Slice.Pattern.Internal.memcmpSlice.congr_simp String.Slice.Pos.get?.eq_1 String.Slice.back.eq_1 String.Slice.front.eq_1)
end Omega
namespace Omega.String.Pos
export _root_.String.Pos (get?_endPos get?_eq_dif get?_eq_dite get?_eq_none get?_eq_none_iff get?_eq_some_get get?_toSlice)
end Omega.String.Pos
namespace Omega.String.Slice
export _root_.String.Slice (back?_eq back?_eq_get? back_eq beq_eq_decide beq_eq_false_iff beq_eq_true_iff beq_list_eq_decide beq_list_eq_false_iff beq_list_iff front?_eq front?_eq_get? front_eq instEquivBEq)
end Omega.String.Slice
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (get?_endPos get?_eq_dif get?_eq_dite get?_eq_none get?_eq_none_iff get?_eq_some_get)
end Omega.String.Slice.Pos
