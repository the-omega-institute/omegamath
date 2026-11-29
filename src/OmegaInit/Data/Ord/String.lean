module
public import Init.Data.Ord.String
public import OmegaInit.Data.Order.Ord
public import OmegaInit.Data.String.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Char
export _root_.Char (instLawfulEqOrd instTransOrd)
end Omega.Char
namespace Omega.String
export _root_.String (compare instLawfulEqOrd instOrd instTransOrd)
end Omega.String
