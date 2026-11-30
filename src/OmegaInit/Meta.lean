module
public import Init.Meta
public import OmegaInit.Meta.Defs
public meta import OmegaInit.Meta.Defs
public meta import OmegaInit.Syntax
public meta import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean
export _root_.Lean (termEval_prec_ termEval_prio_)
end Omega.Lean
namespace Omega.Lean.Parser.Tactic
export _root_.Lean.Parser.Tactic (declareSimpLikeTactic dsimpAutoUnfold dsimpKind simpAllArith simpAllArithBang simpAllAutoUnfold simpAllKind simpArith simpArithBang simpAutoUnfold tacticErw___)
end Omega.Lean.Parser.Tactic
