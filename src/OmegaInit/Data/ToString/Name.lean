module
public import Init.Data.ToString.Name
public import OmegaInit.Data.String.Substring

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Name
export _root_.Lean.Name (escapePart instToString toString toStringWithSep toStringWithToken)
end Omega.Lean.Name
