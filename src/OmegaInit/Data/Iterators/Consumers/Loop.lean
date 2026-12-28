module
public import Init.Data.Iterators.Consumers.Loop
public import OmegaInit.Control.Basic
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop
public import OmegaInit.Data.Iterators.Consumers.Partial
public import OmegaInit.Data.Iterators.Consumers.Total

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std
export _root_.Std (instForInIterOfMonadOfIteratorLoopId instForInPartialOfMonadOfIteratorLoopId instForInTotalOfMonadOfIteratorLoopOfFiniteId instForMIterOfIteratorLoopIdOfMonad instForMPartialOfIteratorLoopIdOfMonad instForMTotalOfMonadOfIteratorLoopOfFiniteId)
end Omega.Std
namespace Omega.Std.Iter
export _root_.Std.Iter (all allM any anyM find? findM? findSome? findSomeM? first? fold foldM instForIn' isEmpty length)
end Omega.Std.Iter
namespace Omega.Std.Iter.Partial
export _root_.Std.Iter.Partial (instForIn')
end Omega.Std.Iter.Partial
namespace Omega.Std.Iter.Total
export _root_.Std.Iter.Total (all allM any anyM find? findM? findSome? findSomeM? first? fold foldM instForIn' isEmpty)
end Omega.Std.Iter.Total
