module
public import Init.Data.Iterators.Combinators.FlatMap
public import OmegaInit.Data.Iterators.Combinators.Monadic.FlatMap

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std.Iter
export _root_.Std.Iter (flatMap flatMapAfter flatMapAfterM flatMapM)
end Omega.Std.Iter
