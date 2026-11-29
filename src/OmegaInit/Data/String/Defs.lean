module
public import Init.Data.String.Defs
public import OmegaInit.Data.String.PosRaw

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (instAppendString)
end Omega
namespace Omega.ByteArray.IsValidUTF8
export _root_.ByteArray.IsValidUTF8 (append)
end Omega.ByteArray.IsValidUTF8
namespace Omega.List
export _root_.List (utf8Encode_append)
end Omega.List
namespace Omega.String
export _root_.String (append fromUTF8 toByteArray_append toUTF8 toUTF8_eq_toByteArray)
end Omega.String
