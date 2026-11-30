module
public import Init.Grind.Attr
public import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Grind
export _root_.Lean.Grind (genHEqPattern genPattern)
end Omega.Lean.Grind
namespace Omega.Lean.Parser
export _root_.Lean.Parser (resetGrindAttrs)
end Omega.Lean.Parser
namespace Omega.Lean.Parser.Attr
export _root_.Lean.Parser.Attr (grind grind! grind!? grind? grindBwd grindCases grindCasesEager grindDef grindEq grindEqBoth grindEqBwd grindEqRhs grindExt grindFunCC grindFwd grindGen grindHom grindHomPred grindInj grindIntro grindLR grindMod grindNorm grindRL grindSym grindUnfold grindUsr lia lia! lia!? lia?)
end Omega.Lean.Parser.Attr
namespace Omega.Lean.Parser.Attr.grind_mod
export _root_.Lean.Parser.Attr.grind_mod (quot)
end Omega.Lean.Parser.Attr.grind_mod
namespace Omega.Lean.Parser.Category
export _root_.Lean.Parser.Category (grind_mod)
end Omega.Lean.Parser.Category
