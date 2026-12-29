module
public import Init.Data.String.Subslice
public import OmegaInit.Data.String.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.Slice.Subslice.cast.congr_simp String.Slice.Subslice.extendLeft.congr_simp String.Slice.Subslice.mk.inj String.Slice.Subslice.mk.noConfusion String.Slice.Subslice.mk.sizeOf_spec String.Slice.Subslice.toSlice.eq_1 String.Slice.subslice.congr_simp)
end Omega
namespace Omega.String.Slice
export _root_.String.Slice (Subslice endExclusive_subslice endExclusive_subsliceFrom endExclusive_toSubslice instInhabitedSubslice startInclusive_subslice startInclusive_subsliceFrom startInclusive_toSubslice subslice subslice! subslice!_eq_subslice subsliceFrom subslice_endPos toSlice_subslice toSlice_subsliceFrom toSubslice)
end Omega.String.Slice
namespace Omega.String.Slice.Subslice
export _root_.String.Slice.Subslice (casesOn cast cast_rfl copy copy_eq ctorIdx endExclusive endExclusive_cast endExclusive_extendLeft endExclusive_ofSliceFrom endExclusive_toSlice ext ext_iff extendLeft extendLeft_extendLeft extendLeft_self instCoeOut instToString isEmpty_toSlice_iff mk noConfusion noConfusionType ofSliceFrom rec recOn startInclusive startInclusive_cast startInclusive_extendLeft startInclusive_le_endExclusive startInclusive_ofSliceFrom startInclusive_toSlice str_toSlice toSlice toString toStringToString_eq toString_eq)
end Omega.String.Slice.Subslice
