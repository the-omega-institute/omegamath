module
public import Init.Data.Iterators.Producers.Monadic.List
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iterators.Types.ListIterator.instIterator.eq_1 Std.Iterators.Types.ListIterator.instIterator.match_1 Std.Iterators.Types.ListIterator.instIterator.match_3 Std.Iterators.Types.ListIterator.mk.inj Std.Iterators.Types.ListIterator.mk.noConfusion Std.Iterators.Types.ListIterator.mk.sizeOf_spec)
end Omega
namespace Omega.List
export _root_.List (iterM)
end Omega.List
namespace Omega.Std.Iterators.Types
export _root_.Std.Iterators.Types (ListIterator)
end Omega.Std.Iterators.Types
namespace Omega.Std.Iterators.Types.ListIterator
export _root_.Std.Iterators.Types.ListIterator (casesOn ctorIdx ext ext_iff instFinite instIterator instIteratorLoop list mk noConfusion noConfusionType rec recOn)
end Omega.Std.Iterators.Types.ListIterator
