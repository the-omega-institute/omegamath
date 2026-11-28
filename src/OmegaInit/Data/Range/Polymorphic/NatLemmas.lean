module
public import Init.Data.Range.Polymorphic.NatLemmas
public import OmegaInit.Data.Range.Polymorphic.Iterators
public import OmegaInit.Data.Range.Polymorphic.Nat

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Nat
export _root_.Nat (size_rcc size_rco size_ric size_rio size_roc size_roo)
end Omega.Nat
namespace Omega.Std.PRange.Nat
export _root_.Std.PRange.Nat (succ?_eq succMany?_eq succMany_eq succ_eq)
end Omega.Std.PRange.Nat
