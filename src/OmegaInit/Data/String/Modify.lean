module
public import Init.Data.String.Modify
public import OmegaInit.Data.String.Termination

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.Pos.Raw.set.match_1 String.Pos.byte.congr_simp String.Pos.set.eq_1)
end Omega
namespace Omega.String
export _root_.String (capitalize decapitalize map mapAux modify remainingBytes_pastModify remainingBytes_pastSet set toLower toUpper)
end Omega.String
namespace Omega.String.Internal
export _root_.String.Internal (capitalizeImpl)
end Omega.String.Internal
namespace Omega.String.Pos
export _root_.String.Pos (appendRight modify offset_pastSet offset_toModifyOfLE offset_toSetOfLE pastModify pastSet set set_eq_append splits_pastSet toModifyOfLE toSetOfLE)
end Omega.String.Pos
namespace Omega.String.Pos.Raw
export _root_.String.Pos.Raw (isValid_add_char_set modify set)
end Omega.String.Pos.Raw
namespace Omega.String.Pos.Raw.IsValid
export _root_.String.Pos.Raw.IsValid (modify_of_le set_of_le)
end Omega.String.Pos.Raw.IsValid
