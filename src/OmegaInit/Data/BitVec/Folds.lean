module
public import Init.Data.BitVec.Folds
public import OmegaInit.Data.BitVec.Basic
public import OmegaInit.Ext

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (BitVec.iunfoldr.fst_eq)
end Omega
namespace Omega.BitVec
export _root_.BitVec (iunfoldr iunfoldr_getLsbD iunfoldr_getLsbD' iunfoldr_replace iunfoldr_replace_snd)
end Omega.BitVec
