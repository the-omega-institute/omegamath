module
public import Init.Tactics
public import OmegaInit.Notation
public import OmegaInit.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (autoParam)
end Omega
namespace Omega.Lean.Parser.Tactic
export _root_.Lean.Parser.Tactic (configItem elimTarget location locationHyp locationType locationWildcard negConfigItem optConfig posConfigItem rwRule rwRuleSeq valConfigItem)
end Omega.Lean.Parser.Tactic
