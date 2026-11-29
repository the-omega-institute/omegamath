module
public import Init.Data.Iterators.Lemmas.Consumers.Monadic.Loop
public import OmegaInit.Data.Iterators.Consumers.Monadic.Collect
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop
public import OmegaInit.Data.List.Control

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.IterM.DefaultConsumers.forIn'.wf.congr_simp Std.IterM.DefaultConsumers.forIn'.wf.induct_unfolding Std.IterM.DefaultConsumers.forIn'_eq_match_step.match_1 Std.IterM.DefaultConsumers.forIn'_eq_match_step.match_3 Std.IterM.findSomeM?_eq_match_step.match_1 Std.IterM.forIn'_eq_match_step.match_1 Std.IterM.length_eq_match_step.match_1)
end Omega
namespace Omega.Std.IterM
export _root_.Std.IterM (count_eq_fold count_eq_forIn drain_eq_fold drain_eq_foldM drain_eq_forIn find?_eq_findM? findM?_eq_findSomeM? findSome?_eq_findSomeM? foldM_eq_forIn fold_eq_forIn length_eq_fold length_eq_forIn)
end Omega.Std.IterM
