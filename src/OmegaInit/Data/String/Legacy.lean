module
public import Init.Data.String.Legacy
public import OmegaInit.Data.String.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (splitAux splitOn splitOnAux splitToList)
end Omega.String
