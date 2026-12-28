module
public import Init.Data.Iterators.Combinators.FilterMap
public import OmegaInit.Data.Iterators.Combinators.Monadic.FilterMap

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std.Iter
export _root_.Std.Iter (filter filterM filterMap filterMapM filterMapWithPostcondition filterWithPostcondition map mapM mapWithPostcondition)
end Omega.Std.Iter
