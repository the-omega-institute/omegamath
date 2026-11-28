module
public import Init.Data.Int.Bitwise.Basic
public import OmegaInit.Data.Int.Basic
public import OmegaInit.Data.Nat.Bitwise.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Int.shiftRight.match_1)
end Omega
namespace Omega.Int
export _root_.Int (instComplement instHShiftLeftNat instHShiftRightNat not shiftLeft shiftRight)
end Omega.Int
