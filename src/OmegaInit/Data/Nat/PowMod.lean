module
public import Init.Data.Nat.PowMod
public import OmegaInit.Data.Nat.Lemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Nat.powMod.eq_def Nat.powMod.induct_unfolding)
end Omega
namespace Omega.Nat
export _root_.Nat (powMod powMod_def powMod_succ powMod_zero)
end Omega.Nat
