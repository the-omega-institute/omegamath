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
export _root_.UInt32 (le_antisymm le_antisymm_iff le_iff_toNat_le le_refl le_total le_trans lt_asymm lt_iff_toNat_lt lt_irrefl lt_trans ne_of_lt not_le not_lt toNat_add toNat_inj toNat_lt toNat_ofNat toNat_ofNat' toNat_ofNatLT toNat_ofNat_of_lt toNat_ofNat_of_lt')
end Omega.UInt32
