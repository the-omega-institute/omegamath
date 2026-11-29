module
public import Init.Data.String.Bootstrap
public import OmegaInit.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.push.match_1)
end Omega
namespace Omega.String
export _root_.String (instInhabited instOfNatRaw push)
end Omega.String
namespace Omega.String.Internal
export _root_.String.Internal (append extract length next offsetOfPos posOf pushn)
end Omega.String.Internal
