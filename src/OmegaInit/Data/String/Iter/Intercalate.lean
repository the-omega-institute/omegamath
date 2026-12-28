module
public import Init.Data.String.Iter.Intercalate
public import OmegaBuild.Finite.String
public import OmegaInit.Data.Iterators.Combinators.Monadic.FilterMap
public import OmegaInit.Data.String.Basic

/-! Namespace aliases to the pinned public interface. -/
public section

namespace Omega.Std.Iter
export OmegaBuild.Finite.String (_finiteIntercalateString _finiteJoinString)
end Omega.Std.Iter
