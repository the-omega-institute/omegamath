module
public import Init.Data.String.Basic
public import OmegaInit.Data.Char.Basic
public import OmegaInit.Data.String.Decode
public import OmegaInit.Data.String.Defs

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ByteArray.utf8Decode?.go ByteArray.utf8Decode?.go.eq_1 ByteArray.utf8Decode?.go.eq_def ByteArray.utf8Decode?.go.match_1 String.Pos.Raw.extract.go₁ String.Pos.Raw.extract.go₁.match_1 String.Pos.Raw.extract.go₂ String.Pos.Raw.extract.match_1 String.Pos.Raw.get?.match_1 String.Pos.Raw.utf8GetAux.match_1)
end Omega
namespace Omega.ByteArray
export _root_.ByteArray (utf8Decode? utf8Decode?_empty)
end Omega.ByteArray
namespace Omega.List
export _root_.List (utf8Decode?_utf8Encode)
end Omega.List
namespace Omega.String
export _root_.String (append_empty decLE decidableLT empty_append ext extract instLE instLT le ofList_append ofList_inj ofList_injective ofList_toList toList toList_append toList_empty toList_inj toList_injective toList_ofList toList_push toList_singleton)
end Omega.String
namespace Omega.String.Internal
export _root_.String.Internal (toArray toArray_empty)
end Omega.String.Internal
namespace Omega.String.Pos
export _root_.String.Pos (isValidUTF8_extract)
end Omega.String.Pos
namespace Omega.String.Pos.Raw
export _root_.String.Pos.Raw (atEnd extract get isValidForSlice_sliceFrom isValidForSlice_sliceTo lt_next next utf8GetAux)
end Omega.String.Pos.Raw
namespace Omega.String.Slice
export _root_.String.Slice (copy rawEndPos_sliceTo sliceFrom sliceTo utf8ByteSize_sliceFrom utf8ByteSize_sliceTo)
end Omega.String.Slice
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (ofSliceFrom ofSliceTo offset_str offset_str_le_offset_endExclusive str)
end Omega.String.Slice.Pos
