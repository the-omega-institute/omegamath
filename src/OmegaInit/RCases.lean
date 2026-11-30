module
public import Init.RCases
public import OmegaInit.Meta.Defs
public meta import OmegaInit.Notation
public meta import OmegaInit.Prelude
public meta import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Parser.Category
export _root_.Lean.Parser.Category (rcasesPat rintroPat)
end Omega.Lean.Parser.Category
namespace Omega.Lean.Parser.Tactic
export _root_.Lean.Parser.Tactic (obtain rcases rcasesPatLo rcasesPatMed rintro)
end Omega.Lean.Parser.Tactic
namespace Omega.Lean.Parser.Tactic.rcasesPat
export _root_.Lean.Parser.Tactic.rcasesPat (clear explicit ignore one paren quot tuple)
end Omega.Lean.Parser.Tactic.rcasesPat
namespace Omega.Lean.Parser.Tactic.rintroPat
export _root_.Lean.Parser.Tactic.rintroPat (binder one quot)
end Omega.Lean.Parser.Tactic.rintroPat
