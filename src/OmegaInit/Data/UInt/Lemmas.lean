module
public import Init.Data.UInt.Lemmas
public import OmegaInit.Data.Nat.Div.Lemmas
public import OmegaInit.Data.UInt.BasicAux

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (UInt32.toNat.inj)
end Omega
namespace Omega.UInt32
export _root_.UInt32 (le_iff_toNat_le lt_iff_toNat_lt lt_trans toNat_add toNat_lt toNat_ofNat toNat_ofNat' toNat_ofNatLT toNat_ofNat_of_lt toNat_ofNat_of_lt')
end Omega.UInt32
