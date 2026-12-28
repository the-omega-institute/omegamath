module
public import Init.Data.Iterators.Consumers.Total
public import OmegaInit.Data.Iterators.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iter.Total.mk.inj Std.Iter.Total.mk.noConfusion Std.Iter.Total.mk.sizeOf_spec)
end Omega
namespace Omega.Std.Iter
export _root_.Std.Iter (Total ensureTermination)
end Omega.Std.Iter
namespace Omega.Std.Iter.Total
export _root_.Std.Iter.Total (casesOn ctorIdx it mk noConfusion noConfusionType rec recOn)
end Omega.Std.Iter.Total
