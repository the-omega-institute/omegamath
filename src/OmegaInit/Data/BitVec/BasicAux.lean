module
public import Init.Data.BitVec.BasicAux
public import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.BitVec
export _root_.BitVec (add instAdd instOfNat instSub isLt ofNatClamp sub)
end Omega.BitVec
