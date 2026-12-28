module
public import Init.Data.Iterators.Lemmas.Combinators.FlatMap
public import OmegaInit.Data.Iterators.Combinators.FilterMap
public import OmegaInit.Data.Iterators.Combinators.FlatMap
public import OmegaInit.Data.Iterators.Consumers.Collect

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iter.flatMap.eq_1 Std.Iter.flatMapM.eq_1 Std.Iter.step.eq_1 Std.Iter.step_flatMapAfter.match_1 Std.Iter.step_flatMapAfterM.match_1 Std.Iter.step_flatMapAfterM.match_3 Std.Iter.step_flatMapAfterM.match_5 Std.Iter.toList_flatMapAfterM.match_1)
end Omega
namespace Omega.Std.Iter
export _root_.Std.Iter (step_flatMap step_flatMapAfter toArray_flatMap toArray_flatMapAfter toList_flatMap toList_flatMapAfter)
end Omega.Std.Iter
namespace Omega.Std.Iterators.Types.Flatten.IsPlausibleStep
export _root_.Std.Iterators.Types.Flatten.IsPlausibleStep (innerDone_flatMapM_pure innerDone_flatMap_pure innerSkip_flatMapM_pure innerSkip_flatMap_pure innerYield_flatMapM_pure innerYield_flatMap_pure outerDone_flatMapM_pure outerDone_flatMap_pure outerSkip_flatMapM_pure outerSkip_flatMap_pure outerYield_flatMapM_pure outerYield_flatMap_pure)
end Omega.Std.Iterators.Types.Flatten.IsPlausibleStep
