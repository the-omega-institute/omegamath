module
public import Init.Data.Iterators.Lemmas.Combinators.Monadic.FlatMap
public import OmegaInit.Data.Iterators.Combinators.Monadic.FlatMap
public import OmegaInit.Data.Iterators.Consumers.Monadic.Collect

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.IterM.flatMap.eq_1 Std.IterM.flatMapM.eq_1 Std.IterM.step_flatMapAfterM.match_1 Std.IterM.step_flatMapAfterM.match_3)
end Omega
namespace Omega.Std.Iterators.Types.Flatten.IsPlausibleStep
export _root_.Std.Iterators.Types.Flatten.IsPlausibleStep (innerDone_flatMap innerDone_flatMapM innerSkip_flatMap innerSkip_flatMapM innerYield_flatMap innerYield_flatMapM outerDone_flatMap outerDone_flatMapM outerSkip_flatMap outerSkip_flatMapM outerYield_flatMap outerYield_flatMapM)
end Omega.Std.Iterators.Types.Flatten.IsPlausibleStep
