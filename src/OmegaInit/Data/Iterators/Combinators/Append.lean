module
public import Init.Data.Iterators.Combinators.Append
public import OmegaInit.Data.Iterators.Combinators.Monadic.Append

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std.Iter
export _root_.Std.Iter (append)
end Omega.Std.Iter
namespace Omega.Std.Iter.Intermediate
export _root_.Std.Iter.Intermediate (appendSnd)
end Omega.Std.Iter.Intermediate
