module
public import Init.Data.String.Extra
public import OmegaInit.Data.String.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.Pos.Raw.next'.congr_simp)
end Omega
namespace Omega.String
export _root_.String (crlfToLf removeLeadingSpaces utf8DecodeChar? validateUTF8)
end Omega.String
