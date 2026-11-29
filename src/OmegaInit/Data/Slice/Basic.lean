module
public import Init.Data.Slice.Basic
public import OmegaInit.Core

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Slice.mk.noConfusion)
end Omega
namespace Omega.Std
export _root_.Std (Slice)
end Omega.Std
namespace Omega.Std.Slice
export _root_.Std.Slice (Self casesOn ctorIdx internalRepresentation mk noConfusion noConfusionType rec recOn)
end Omega.Std.Slice
namespace Omega.Std.Slice.Self
export _root_.Std.Slice.Self (casesOn eq mk rec recOn)
end Omega.Std.Slice.Self
