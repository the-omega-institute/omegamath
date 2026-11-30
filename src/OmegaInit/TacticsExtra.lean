module
public import Init.TacticsExtra
public import OmegaInit.Meta.Defs
public import OmegaInit.Notation
public import OmegaInit.Prelude
public import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Parser.Tactic
export _root_.Lean.Parser.Tactic (tacticApply_mod_cast_ tacticExact_mod_cast_ tacticIterate____ tacticRw_mod_cast___)
end Omega.Lean.Parser.Tactic
