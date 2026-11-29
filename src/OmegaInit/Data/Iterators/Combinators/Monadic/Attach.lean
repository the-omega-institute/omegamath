module
public import Init.Data.Iterators.Combinators.Monadic.Attach
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (InvImage.eq_1 Nat.lt_wfRel.eq_1 Std.IterM.finitelyManySkips.congr_simp Std.IterM.finitelyManySteps.congr_simp Std.Iterators.Types.Attach.mk.congr_simp Std.Iterators.Types.Attach.mk.inj Std.Iterators.Types.Attach.mk.noConfusion Std.Iterators.Types.Attach.mk.sizeOf_spec)
end Omega
namespace Omega.Std.IterM
export _root_.Std.IterM (attachWith)
end Omega.Std.IterM
namespace Omega.Std.Iterators.Types
export _root_.Std.Iterators.Types (Attach)
end Omega.Std.Iterators.Types
namespace Omega.Std.Iterators.Types.Attach
export _root_.Std.Iterators.Types.Attach (casesOn ctorIdx inner instFinite instFinitenessRelation instIterator instProductive instProductivenessRelation invariant mk noConfusion noConfusionType rec recOn)
end Omega.Std.Iterators.Types.Attach
namespace Omega.Std.Iterators.Types.Attach.Monadic
export _root_.Std.Iterators.Types.Attach.Monadic (modifyStep)
end Omega.Std.Iterators.Types.Attach.Monadic
