module
public import Init.Data.String.ToSlice
public import OmegaInit.Data.String.Defs

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.ToSlice.mk.noConfusion)
end Omega
namespace Omega.String
export _root_.String (ToSlice instToSlice instToSliceSlice)
end Omega.String
namespace Omega.String.ToSlice
export _root_.String.ToSlice (casesOn ctorIdx mk noConfusion noConfusionType rec recOn toSlice)
end Omega.String.ToSlice
