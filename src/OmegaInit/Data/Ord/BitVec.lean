module
public import Init.Data.Ord.BitVec
public import OmegaInit.Data.Order.Ord

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.BitVec
export _root_.BitVec (instLawfulEqOrd instTransOrd)
end Omega.BitVec
