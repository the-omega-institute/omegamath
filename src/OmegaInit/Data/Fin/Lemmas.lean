module
public import Init.Data.Fin.Lemmas
public import OmegaInit.Data.Fin.Basic
public import OmegaInit.Data.Int.Basic
public import OmegaInit.Data.Nat.PowMod
public import OmegaInit.Data.Order.Classes

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Fin.mk.inj_iff Fin.ofNat.congr_simp)
end Omega
namespace Omega.Fin
export _root_.Fin (castSucc_natAdd cast_natAdd_zero cast_refl coe_natAdd div_val ext ext_iff instIsLinearOrder instLawfulOrderLT instNatPow intCast is_le' is_lt le_antisymm le_antisymm_iff le_def le_of_lt lt_def mk_eq_zero mul_assoc mul_comm mul_def natAdd_cast natAdd_last natAdd_mk ne_of_lt npow ofNat_add pow_succ pow_zero val_add val_cast val_eq_zero val_mod val_mul val_natAdd val_pow val_sub val_succ zero_eq_mk zero_le)
end Omega.Fin
namespace Omega.Fin.IntCast
export _root_.Fin.IntCast (instIntCast)
end Omega.Fin.IntCast
namespace Omega.Fin.NatCast
export _root_.Fin.NatCast (instNatCast)
end Omega.Fin.NatCast
