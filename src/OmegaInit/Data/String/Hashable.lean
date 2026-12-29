module
public import Init.Data.String.Hashable
public import OmegaInit.Data.Hashable
public import OmegaInit.Data.String.Defs

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.instHashablePos.hash String.instHashablePos_1.hash String.instHashableRaw.hash)
end Omega
namespace Omega.String
export _root_.String (instHashablePos instHashablePos_1 instHashableRaw)
end Omega.String
