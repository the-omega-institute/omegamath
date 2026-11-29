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
export _root_.Fin (castSucc_natAdd cast_natAdd_zero coe_natAdd ext ext_iff instIsLinearOrder instLawfulOrderLT instNatPow intCast is_le' is_lt le_def lt_def mk_eq_zero natAdd_cast natAdd_last natAdd_mk npow pow_succ pow_zero val_cast val_natAdd val_pow zero_eq_mk zero_le)
end Omega.Fin
namespace Omega.Fin.IntCast
export _root_.Fin.IntCast (instIntCast)
end Omega.Fin.IntCast
namespace Omega.Fin.NatCast
export _root_.Fin.NatCast (instNatCast)
end Omega.Fin.NatCast
