module
public import Init.Data.Iterators.Consumers.Monadic.Partial
public import OmegaInit.Data.Iterators.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.IterM.Partial.mk.inj Std.IterM.Partial.mk.noConfusion Std.IterM.Partial.mk.sizeOf_spec)
end Omega
namespace Omega.Std.IterM
export _root_.Std.IterM (Partial allowNontermination)
end Omega.Std.IterM
namespace Omega.Std.IterM.Partial
export _root_.Std.IterM.Partial (casesOn ctorIdx it mk noConfusion noConfusionType rec recOn)
end Omega.Std.IterM.Partial
