module
public import Init.Data.Iterators.Lemmas.Combinators.Monadic.Append
public import OmegaInit.Data.Iterators.Combinators.Monadic.Append
public import OmegaInit.Data.Iterators.Consumers.Monadic.Collect

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.IterM.Intermediate.appendSnd.eq_1 Std.IterM.append.eq_1 Std.IterM.step.eq_1 Std.IterM.step_append.match_1 Std.PlausibleIterStep.yield.congr_simp)
end Omega
namespace Omega.Std.IterM
export _root_.Std.IterM (step_append)
end Omega.Std.IterM
namespace Omega.Std.IterM.Intermediate
export _root_.Std.IterM.Intermediate (step_appendSnd)
end Omega.Std.IterM.Intermediate
