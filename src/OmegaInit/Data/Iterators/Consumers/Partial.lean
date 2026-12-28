module
public import Init.Data.Iterators.Consumers.Partial
public import OmegaInit.Data.Iterators.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iter.Partial.mk.inj Std.Iter.Partial.mk.noConfusion Std.Iter.Partial.mk.sizeOf_spec)
end Omega
namespace Omega.Std.Iter
export _root_.Std.Iter (Partial allowNontermination)
end Omega.Std.Iter
namespace Omega.Std.Iter.Partial
export _root_.Std.Iter.Partial (casesOn ctorIdx it mk noConfusion noConfusionType rec recOn)
end Omega.Std.Iter.Partial
