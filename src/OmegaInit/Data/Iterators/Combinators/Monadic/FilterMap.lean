module
public import Init.Data.Iterators.Combinators.Monadic.FilterMap
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop
public import OmegaInit.Data.Iterators.PostconditionMonad

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iterators.Types.FilterMap.instIterator.match_1 Std.Iterators.Types.FilterMap.instIterator.match_3 Std.Iterators.Types.FilterMap.mk.inj Std.Iterators.Types.FilterMap.mk.noConfusion Std.Iterators.Types.Map.instFinite Std.Iterators.Types.Map.instIterator Std.Iterators.Types.Map.instIterator_eq_filterMapInstIterator Std.Iterators.Types.Map.instProductive)
end Omega
namespace Omega.Std.IterM
export _root_.Std.IterM (filter filterM filterMap filterMapM filterMapWithPostcondition filterWithPostcondition map mapM mapWithPostcondition)
end Omega.Std.IterM
namespace Omega.Std.IterM.InternalCombinators
export _root_.Std.IterM.InternalCombinators (filterMap map)
end Omega.Std.IterM.InternalCombinators
namespace Omega.Std.Iterators.Types
export _root_.Std.Iterators.Types (FilterMap Map)
end Omega.Std.Iterators.Types
namespace Omega.Std.Iterators.Types.FilterMap
export _root_.Std.Iterators.Types.FilterMap (PlausibleStep casesOn inner instFinite instIterator mk noConfusion noConfusionType rec recOn)
end Omega.Std.Iterators.Types.FilterMap
namespace Omega.Std.Iterators.Types.FilterMap.PlausibleStep
export _root_.Std.Iterators.Types.FilterMap.PlausibleStep (casesOn done rec recOn skip yieldNone yieldSome)
end Omega.Std.Iterators.Types.FilterMap.PlausibleStep
