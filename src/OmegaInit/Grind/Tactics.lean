module
public import Init.Grind.Tactics
public import OmegaInit.Core
public import OmegaInit.Grind.Interactive

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Parser.Tactic
export _root_.Lean.Parser.Tactic (cutsat grind grindTrace grind_linarith grind_order grobner lia sym)
end Omega.Lean.Parser.Tactic
