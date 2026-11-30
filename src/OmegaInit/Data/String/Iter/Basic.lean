module
public import Init.Data.String.Iter.Basic
public import OmegaBuild.Finite.String
public import OmegaInit.Data.Iterators.Combinators.FilterMap
public import OmegaInit.Data.Iterators.Consumers.Collect

/-! Namespace aliases to the pinned public interface. -/
public section

namespace Omega.Std.Iter
export OmegaBuild.Finite.String (_finiteToStringArray _finiteToStringList)
end Omega.Std.Iter
