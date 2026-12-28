module
public import Init.Data.Iterators.Combinators.Monadic.ULift
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iterators.Types.ULiftIterator.Monadic.modifyStep.match_1 Std.Iterators.Types.ULiftIterator.mk.inj Std.Iterators.Types.ULiftIterator.mk.noConfusion Std.Iterators.Types.ULiftIterator.mk.sizeOf_spec Std.Iterators.ULiftT.run Std.Iterators.ULiftT.run_bind Std.Iterators.ULiftT.run_map Std.Iterators.ULiftT.run_pure)
end Omega
namespace Omega.Std.IterM
export _root_.Std.IterM (uLift)
end Omega.Std.IterM
namespace Omega.Std.Iterators
export _root_.Std.Iterators (ULiftT instMonadULiftT)
end Omega.Std.Iterators
namespace Omega.Std.Iterators.Types
export _root_.Std.Iterators.Types (ULiftIterator)
end Omega.Std.Iterators.Types
namespace Omega.Std.Iterators.Types.ULiftIterator
export _root_.Std.Iterators.Types.ULiftIterator (casesOn ctorIdx inner instFinite instIterator instProductive mk noConfusion noConfusionType rec recOn)
end Omega.Std.Iterators.Types.ULiftIterator
namespace Omega.Std.Iterators.Types.ULiftIterator.Monadic
export _root_.Std.Iterators.Types.ULiftIterator.Monadic (modifyStep)
end Omega.Std.Iterators.Types.ULiftIterator.Monadic
