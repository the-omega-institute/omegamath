module
public import Init.Data.Array.BasicAux
public import OmegaInit.Data.Array.Set
public import OmegaInit.Util

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Array
export _root_.Array (mapM' mapMono mapMonoM of_push_eq_push)
end Omega.Array
