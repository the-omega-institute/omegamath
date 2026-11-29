module
public import Init.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.Iterators.Consumers.Monadic.Collect
public import OmegaInit.Data.Iterators.Consumers.Partial
public import OmegaInit.Data.Iterators.Consumers.Total

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std.Iter.Total
export _root_.Std.Iter.Total (toArray toList toListRev)
end Omega.Std.Iter.Total
