module
public import Init.Data.Iterators.Lemmas.Consumers.Loop
public import OmegaInit.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.Iterators.Consumers.Loop
public import OmegaInit.Data.List.Monadic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iter.forIn'_eq_match_step.match_3)
end Omega
namespace Omega.Std.Iter
export _root_.Std.Iter (fold_eq_forIn fold_eq_match_step foldl_toList forIn'_eq forIn_eq)
end Omega.Std.Iter
