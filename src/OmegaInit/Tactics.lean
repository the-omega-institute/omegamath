module
public import Init.Tactics
public meta import OmegaInit.Notation
public import OmegaInit.Prelude
public meta import OmegaInit.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (autoParam)
end Omega
namespace Omega.Lean.Parser.Tactic
export _root_.Lean.Parser.Tactic (bvTypes configItem constructor constructorBang discharger dsimpArg dsimpArgs elimTarget location locationHyp locationType locationWildcard negConfigItem optConfig posConfigItem rwRule rwRuleSeq simpArg simpArgs simpErase simpLemma simpPost simpPre simpStar valConfigItem)
end Omega.Lean.Parser.Tactic
