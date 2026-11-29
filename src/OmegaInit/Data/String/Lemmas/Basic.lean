module
public import Init.Data.String.Lemmas.Basic
public import OmegaInit.Data.String.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (empty_eq_iff push_ne_empty singleton_ne_empty)
end Omega.String
