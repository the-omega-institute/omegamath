module
public import Init.Data.BitVec.Bootstrap
public import OmegaInit.Data.BitVec.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.BitVec
export _root_.BitVec (eq_of_toNat_eq toNat_ofNat)
end Omega.BitVec
