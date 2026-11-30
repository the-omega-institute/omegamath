module
public import Init.Data.Range.Polymorphic.IntLemmas
public import OmegaInit.Data.Range.Polymorphic.Int
public import OmegaInit.Data.Range.Polymorphic.Iterators

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Int
export _root_.Int (induct_rcc_left induct_rco_left induct_roc_left induct_roo_left size_rcc size_rco size_roc size_roo)
end Omega.Int
namespace Omega.Std.PRange.Int
export _root_.Std.PRange.Int (succ?_eq succMany?_eq succMany_eq succ_eq)
end Omega.Std.PRange.Int
