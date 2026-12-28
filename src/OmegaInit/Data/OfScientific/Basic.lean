module
public import Init.Data.OfScientific.Basic
public import OmegaInit.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (OfScientific OfScientific.mk.noConfusion)
end Omega
namespace Omega.OfScientific
export _root_.OfScientific (casesOn ctorIdx mk noConfusion noConfusionType ofScientific rec recOn)
end Omega.OfScientific
