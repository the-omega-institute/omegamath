module
public import Init.Data.String.Defs
public import OmegaInit.Data.String.PosRaw

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.utf8EncodeChar.eq_def String.utf8EncodeChar.fun_cases_unfolding instAppendString)
end Omega
namespace Omega.ByteArray.IsValidUTF8
export _root_.ByteArray.IsValidUTF8 (append)
end Omega.ByteArray.IsValidUTF8
namespace Omega.List
export _root_.List (utf8Encode_append utf8Encode_cons utf8Encode_singleton)
end Omega.List
namespace Omega.String
export _root_.String (append exists_eq_ofList fromUTF8 toByteArray_append toByteArray_inj toByteArray_ofList toUTF8 toUTF8_eq_toByteArray)
end Omega.String
