module
public import Init.Data.Char.Lemmas
public import OmegaInit.Data.Char.Basic
public import OmegaInit.Ext

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Char.isDigit.eq_1 Char.ofNat.eq_1)
end Omega
namespace Omega.Char
export _root_.Char (eq_of_val_eq isDigit_iff_toNat leAntisymm leRefl leTotal leTrans le_antisymm le_def le_refl le_total le_trans ltAsymm ltIrrefl ltTrans ltTrichotomous lt_asymm lt_def lt_iff_val_lt_val lt_irrefl lt_trans ne_of_lt notLTAntisymm notLTTotal notLTTrans not_le not_lt ofNat_toNat toNat_inj toNat_mk toNat_val toString_eq_singleton toUInt8_val val_inj)
end Omega.Char
