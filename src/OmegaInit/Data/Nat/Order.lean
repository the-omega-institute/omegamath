module
public import Init.Data.Nat.Order
public import OmegaInit.Data.Nat.Basic
public import OmegaInit.Data.Order.Classes

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Nat
export _root_.Nat (instIsLinearOrder instLawfulOrderLT instLawfulOrderMax instLawfulOrderMin)
end Omega.Nat
