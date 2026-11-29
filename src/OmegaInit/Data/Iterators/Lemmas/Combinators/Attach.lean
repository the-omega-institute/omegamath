module
public import Init.Data.Iterators.Lemmas.Combinators.Attach
public import OmegaInit.Data.Array.Attach
public import OmegaInit.Data.Iterators.Combinators.Attach
public import OmegaInit.Data.Iterators.Consumers.Loop
public import OmegaInit.Data.Iterators.Lemmas.Consumers.Collect

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iter.attachWith.congr_simp)
end Omega
namespace Omega.Std.Iter
export _root_.Std.Iter (unattach_eq_toIter_unattach_toIterM)
end Omega.Std.Iter
