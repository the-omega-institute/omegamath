module
public import Init.Data.Nat.Sqrt.Lemmas
public import OmegaInit.Data.Nat.Sqrt.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Nat.sqrt.eq_1)
end Omega
namespace Omega.Nat
export _root_.Nat (lt_succ_sqrt sqrt_le)
end Omega.Nat
