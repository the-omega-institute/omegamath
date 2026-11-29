module
public import Init.Data.String.Length
public import OmegaInit.Data.String.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Nat.repeat.eq_1 Nat.repeat.eq_2 Nat.repeat.eq_def)
end Omega
namespace Omega.Char
export _root_.Char (length_toString)
end Omega.Char
namespace Omega.List
export _root_.List (length_asString)
end Omega.List
namespace Omega.String
export _root_.String (length length_append length_data length_empty length_ofList length_push length_pushn length_singleton length_toList)
end Omega.String
namespace Omega.String.Internal
export _root_.String.Internal (size_toArray)
end Omega.String.Internal
