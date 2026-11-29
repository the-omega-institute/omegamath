module
public import Init.Data.Slice.Array.Iterator
public import OmegaInit.Data.Array.Subarray
public import OmegaInit.Data.Slice.Operations
public import OmegaInit.Data.ToString.Extra

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Subarray.copy Subarray.copy_eq_toArray Subarray.forIn Subarray.instToIterator Subarray.sliceToArray_eq_toArray SubarrayIterator SubarrayIterator.mk.inj SubarrayIterator.mk.noConfusion SubarrayIterator.mk.sizeOf_spec SubarrayIterator.step.eq_1 SubarrayIterator.step.match_1 instCoeSubarrayArray instForInSubarrayOfMonad instIteratorLoopSubarrayIteratorIdOfMonad instIteratorSubarrayIteratorId instIteratorSubarrayIteratorId.eq_1)
end Omega
namespace Omega.Array
export _root_.Array (instAppendSubarray instReprSubarray instToStringSubarray ofSubarray)
end Omega.Array
namespace Omega.Array.Subarray
export _root_.Array.Subarray (repr)
end Omega.Array.Subarray
namespace Omega.SubarrayIterator
export _root_.SubarrayIterator (casesOn ctorIdx instFinite mk noConfusion noConfusionType rec recOn step xs)
end Omega.SubarrayIterator
