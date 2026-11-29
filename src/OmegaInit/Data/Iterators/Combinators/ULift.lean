module
public import Init.Data.Iterators.Combinators.ULift
public import OmegaInit.Data.Iterators.Combinators.Monadic.ULift

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std.Iter
export _root_.Std.Iter (uLift)
end Omega.Std.Iter
namespace Omega.Std.Iterators.Types.ULiftIterator
export _root_.Std.Iterators.Types.ULiftIterator (modifyStep)
end Omega.Std.Iterators.Types.ULiftIterator
