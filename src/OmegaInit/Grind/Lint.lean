module
public import Init.Grind.Lint
public import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Grind
export _root_.Lean.Grind (grindLintCheck grindLintInspect grindLintMute grindLintSkip)
end Omega.Lean.Grind
