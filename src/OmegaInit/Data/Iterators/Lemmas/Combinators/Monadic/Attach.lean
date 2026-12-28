module
public import Init.Data.Iterators.Lemmas.Combinators.Monadic.Attach
public import OmegaInit.Data.Iterators.Combinators.Monadic.Attach
public import OmegaInit.Data.Iterators.Consumers.Monadic.Collect
public import OmegaInit.Data.List.Attach

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.IterM.attachWith.congr_simp Std.IterM.attachWith.eq_1)
end Omega
namespace Omega.Std.IterM
export _root_.Std.IterM (step_attachWith)
end Omega.Std.IterM
