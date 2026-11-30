module
public import Init.Data.Slice.List.Basic
public import OmegaInit.Data.Slice.Basic
public import OmegaInit.Data.Slice.Notation

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ListSlice Std.Slice.Internal.ListSliceData.mk.inj Std.Slice.Internal.ListSliceData.mk.noConfusion Std.Slice.Internal.ListSliceData.mk.sizeOf_spec instSliceableListNatListSlice instSliceableListNatListSlice_1 instSliceableListNatListSlice_2 instSliceableListNatListSlice_3 instSliceableListNatListSlice_4 instSliceableListNatListSlice_5 instSliceableListNatListSlice_6 instSliceableListNatListSlice_7 instSliceableListNatListSlice_8 instSliceableListSliceNat instSliceableListSliceNat.match_1 instSliceableListSliceNat_1 instSliceableListSliceNat_2 instSliceableListSliceNat_3 instSliceableListSliceNat_4 instSliceableListSliceNat_5 instSliceableListSliceNat_6 instSliceableListSliceNat_7 instSliceableListSliceNat_8)
end Omega
namespace Omega.List
export _root_.List (toSlice toUnboundedSlice)
end Omega.List
namespace Omega.Std.Slice.Internal
export _root_.Std.Slice.Internal (ListSliceData)
end Omega.Std.Slice.Internal
namespace Omega.Std.Slice.Internal.ListSliceData
export _root_.Std.Slice.Internal.ListSliceData (casesOn ctorIdx list mk noConfusion noConfusionType rec recOn stop)
end Omega.Std.Slice.Internal.ListSliceData
