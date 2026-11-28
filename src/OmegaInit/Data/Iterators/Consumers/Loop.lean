module
public import Init.Data.Iterators.Consumers.Loop
public import OmegaInit.Control.Basic
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std
export _root_.Std (instForInIterOfMonadOfIteratorLoopId)
end Omega.Std
namespace Omega.Std.Iter
export _root_.Std.Iter (fold foldM instForIn')
end Omega.Std.Iter
