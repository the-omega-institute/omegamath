module
public import Init.Guard
public import OmegaInit.Conv

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Parser
export _root_.Lean.Parser (colon colonA colonD colonEq colonEqA colonEqD colonEqR colonEqS colonR colonS equal equalA equalD equalR equalS)
end Omega.Lean.Parser
namespace Omega.Lean.Parser.Command
export _root_.Lean.Parser.Command (guardCmd guardExprCmd)
end Omega.Lean.Parser.Command
namespace Omega.Lean.Parser.Tactic
export _root_.Lean.Parser.Tactic (guardExpr guardExprConv guardHyp guardHypConv guardTarget guardTargetConv)
end Omega.Lean.Parser.Tactic
