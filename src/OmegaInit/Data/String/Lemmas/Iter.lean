module
public import Init.Data.String.Lemmas.Iter
public import OmegaInit.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.String.Iter.Intercalate
public import OmegaInit.Data.String.Slice

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std.Iter
export _root_.Std.Iter (intercalateString_eq joinString_eq)
end Omega.Std.Iter
