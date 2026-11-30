module
public import Init.Data.Iterators.Lemmas.Consumers.Collect
public import OmegaInit.Data.Iterators.Consumers.Access
public import OmegaInit.Data.Iterators.Consumers.Collect

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iter.Total.toArray.congr_simp Std.Iter.Total.toList.congr_simp Std.Iter.Total.toListRev.congr_simp Std.Iter.toArray_eq_match_step.match_1)
end Omega
namespace Omega.Std.Iter
export _root_.Std.Iter (toArray_eq_toArray_toIterM toArray_toList toList_ensureTermination toList_ensureTermination_eq_match_step toList_eq_match_step toList_eq_toList_toIterM toList_toArray)
end Omega.Std.Iter
