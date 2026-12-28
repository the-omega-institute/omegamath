module
public import Init.Data.Slice.Lemmas
public import OmegaInit.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.List.Control
public import OmegaInit.Data.Slice.Operations

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std.Slice.Internal
export _root_.Std.Slice.Internal (foldlM_iter foldl_iter)
end Omega.Std.Slice.Internal
