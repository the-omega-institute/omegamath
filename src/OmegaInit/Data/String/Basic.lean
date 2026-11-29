module
public import Init.Data.String.Basic
public import OmegaInit.Data.Char.Basic
public import OmegaInit.Data.String.Decode
public import OmegaInit.Data.String.Defs

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ByteArray.utf8Decode?.go ByteArray.utf8Decode?.go.eq_1 ByteArray.utf8Decode?.go.eq_def ByteArray.utf8Decode?.go.match_1 String.Pos.Raw.utf8GetAux.match_1)
end Omega
namespace Omega.ByteArray
export _root_.ByteArray (utf8Decode?)
end Omega.ByteArray
namespace Omega.List
export _root_.List (utf8Decode?_utf8Encode)
end Omega.List
namespace Omega.String
export _root_.String (decLE decidableLT ext instLE instLT le ofList_toList toList toList_injective toList_ofList)
end Omega.String
namespace Omega.String.Internal
export _root_.String.Internal (toArray)
end Omega.String.Internal
namespace Omega.String.Pos.Raw
export _root_.String.Pos.Raw (get next utf8GetAux)
end Omega.String.Pos.Raw
