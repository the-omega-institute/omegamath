module
public import Init.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap
public import OmegaInit.Control.MonadAttach
public import OmegaInit.Data.Iterators.Combinators.Monadic.FilterMap
public import OmegaInit.Data.Iterators.Consumers.Monadic.Collect
public import OmegaInit.Data.List.Control
public import OmegaInit.Data.Option.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.IterM.forIn_filterMapWithPostcondition.match_1 Std.IterM.step_filterM.match_1 Std.IterM.step_filterMap.match_1 Std.IterM.step_filterMapM.match_1 Std.IterM.step_filterMapWithPostcondition.match_1 Std.IterM.step_filterMapWithPostcondition.match_3 Std.IterM.toList_filterMapWithPostcondition_filterMapWithPostcondition.match_1)
end Omega
namespace Omega.Std.IterM
export _root_.Std.IterM (step_filterMapM step_filterMapWithPostcondition)
end Omega.Std.IterM
