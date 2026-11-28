module
public import Init.Data.Iterators.ToIterator
public import OmegaInit.Data.Iterators.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.ToIterator.mk.noConfusion)
end Omega
namespace Omega.Std
export _root_.Std (ToIterator)
end Omega.Std
namespace Omega.Std.ToIterator
export _root_.Std.ToIterator (casesOn ctorIdx iter iterM iterMInternal iterM_eq iter_eq mk noConfusion noConfusionType of ofM rec recOn)
end Omega.Std.ToIterator
