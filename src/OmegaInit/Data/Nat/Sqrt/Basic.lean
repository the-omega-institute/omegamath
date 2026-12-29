module
public import Init.Data.Nat.Sqrt.Basic
public import OmegaInit.Data.Nat.Bitwise.Basic
public import OmegaInit.Data.Nat.Log2

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Nat.sqrt.iter Nat.sqrt.iter.eq_def dite.congr_simp)
end Omega
namespace Omega.Nat
export _root_.Nat (sqrt)
end Omega.Nat
