module
public import Init.Data.Option.BasicAux
public import OmegaInit.Util

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Option.get!.match_1)
end Omega
namespace Omega.Option
export _root_.Option (get!)
end Omega.Option
