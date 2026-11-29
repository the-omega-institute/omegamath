module
public import Init.Data.Iterators.Combinators.Monadic.Take
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (InvImage.eq_1 Std.IterM.finitelyManySkips.congr_simp Std.IterM.finitelyManySteps.congr_simp Std.IterM.take.eq_1 Std.IterM.take.surjective_of_zero_lt Std.Iterators.Types.Take.Rel.congr_simp Std.Iterators.Types.Take.instIterator.match_1 Std.Iterators.Types.Take.mk.congr_simp Std.Iterators.Types.Take.mk.inj Std.Iterators.Types.Take.mk.noConfusion Std.Iterators.Types.Take.mk.sizeOf_spec)
end Omega
namespace Omega.Std.IterM
export _root_.Std.IterM (take toTake)
end Omega.Std.IterM
namespace Omega.Std.Iterators.Types
export _root_.Std.Iterators.Types (Take)
end Omega.Std.Iterators.Types
namespace Omega.Std.Iterators.Types.Take
export _root_.Std.Iterators.Types.Take (PlausibleStep Rel casesOn countdown ctorIdx finite inner instFinite instIterator mk noConfusion noConfusionType rec recOn rel_of_countdown rel_of_inner rel_of_zero_of_inner)
end Omega.Std.Iterators.Types.Take
namespace Omega.Std.Iterators.Types.Take.PlausibleStep
export _root_.Std.Iterators.Types.Take.PlausibleStep (casesOn depleted done rec recOn skip yield)
end Omega.Std.Iterators.Types.Take.PlausibleStep
