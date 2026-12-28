module
public import Init.Data.Iterators.Lemmas.Combinators.Monadic.Take
public import OmegaInit.Data.Iterators.Combinators.Monadic.Take
public import OmegaInit.Data.Iterators.Consumers.Monadic.Collect

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.IterM.step.eq_1 Std.IterM.step_take.match_1 Std.IterM.step_take.match_3 Std.IterM.toTake.congr_simp Std.IterM.toTake.eq_1 Std.PlausibleIterStep.yield.congr_simp)
end Omega
namespace Omega.Std.IterM
export _root_.Std.IterM (step_take step_toTake toList_take_zero)
end Omega.Std.IterM
namespace Omega.Std.Iterators.Types.Take
export _root_.Std.Iterators.Types.Take (isPlausibleStep_take_skip isPlausibleStep_take_yield)
end Omega.Std.Iterators.Types.Take
