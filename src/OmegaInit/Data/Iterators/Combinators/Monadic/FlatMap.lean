module
public import Init.Data.Iterators.Combinators.Monadic.FlatMap
public import OmegaInit.Data.Iterators.Combinators.Monadic.FilterMap

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iterators.Types.Flatten.instIterator.match_1 Std.Iterators.Types.Flatten.instIterator.match_3 Std.Iterators.Types.Flatten.instIterator.match_5 Std.Iterators.Types.Flatten.mk.inj Std.Iterators.Types.Flatten.mk.noConfusion Std.Iterators.Types.Flatten.mk.sizeOf_spec)
end Omega
namespace Omega.Std.IterM
export _root_.Std.IterM (flatMap flatMapAfter flatMapAfterM flatMapM)
end Omega.Std.IterM
namespace Omega.Std.Iterators.Types
export _root_.Std.Iterators.Types (Flatten)
end Omega.Std.Iterators.Types
namespace Omega.Std.Iterators.Types.Flatten
export _root_.Std.Iterators.Types.Flatten (IsPlausibleStep casesOn ctorIdx ext ext_iff instFinite instIterator instProductive it₁ it₂ mk noConfusion noConfusionType rec recOn)
end Omega.Std.Iterators.Types.Flatten
namespace Omega.Std.Iterators.Types.Flatten.IsPlausibleStep
export _root_.Std.Iterators.Types.Flatten.IsPlausibleStep (casesOn innerDone innerSkip innerYield outerDone outerSkip outerYield rec recOn)
end Omega.Std.Iterators.Types.Flatten.IsPlausibleStep
