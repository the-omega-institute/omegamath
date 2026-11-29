module
public import Init.Data.Iterators.Consumers.Monadic.Collect
public import OmegaInit.Data.Iterators.Consumers.Monadic.Partial
public import OmegaInit.Data.Iterators.Consumers.Monadic.Total
public import OmegaInit.Ext
public import OmegaInit.WFExtrinsicFix

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.IterM.toArray.RecursionRel Std.IterM.toArray.go.match_1 Std.IterM.toListRev.match_1)
end Omega
namespace Omega.Std.IterM.Total
export _root_.Std.IterM.Total (toArray toList toListRev)
end Omega.Std.IterM.Total
