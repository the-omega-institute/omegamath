module
public import Init.Data.Iterators.Consumers.Monadic.Total
public import OmegaInit.Data.Iterators.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.IterM.Total.mk.inj Std.IterM.Total.mk.noConfusion Std.IterM.Total.mk.sizeOf_spec)
end Omega
namespace Omega.Std.IterM
export _root_.Std.IterM (Total ensureTermination)
end Omega.Std.IterM
namespace Omega.Std.IterM.Total
export _root_.Std.IterM.Total (casesOn ctorIdx it mk noConfusion noConfusionType rec recOn)
end Omega.Std.IterM.Total
