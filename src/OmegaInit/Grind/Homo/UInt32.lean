module
public import Init.Grind.Homo.UInt32
public import OmegaInit.Data.SInt.Bitwise
public import OmegaInit.Data.SInt.Lemmas
public import OmegaInit.Data.UInt.Bitwise
public import OmegaInit.Data.UInt.Lemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Grind.UInt32
export _root_.Lean.Grind.UInt32 (toBitVec_OfNat_ofNat toBitVec_ofNat toNat_eq_toBitVec_toNat)
end Omega.Lean.Grind.UInt32
