module
public import Init.Grind.Ring.OfScientific
public import OmegaInit.Data.OfScientific.Basic
public import OmegaInit.Grind.Ring.Field

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Grind
export _root_.Lean.Grind (LawfulOfScientific)
end Omega.Lean.Grind
namespace Omega.Lean.Grind.LawfulOfScientific
export _root_.Lean.Grind.LawfulOfScientific (casesOn mk ofScientific_def rec recOn)
end Omega.Lean.Grind.LawfulOfScientific
