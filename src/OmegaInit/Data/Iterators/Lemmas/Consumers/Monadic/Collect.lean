module
public import Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect
public import OmegaInit.Control.Lawful
public import OmegaInit.Data.Iterators.Consumers.Monadic.Collect

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.IterM.Total.toArray.congr_simp Std.IterM.Total.toListRev.congr_simp Std.IterM.finitelyManySteps.congr_simp Std.IterM.toArray_eq_match_step.match_1)
end Omega
namespace Omega.Std.IterM
export _root_.Std.IterM (toArray_ensureTermination toArray_toList toArray_toList_ensureTermination toListRev_ensureTermination_eq_toListRev toList_ensureTermination toList_toArray toList_toArray_ensureTermination)
end Omega.Std.IterM
