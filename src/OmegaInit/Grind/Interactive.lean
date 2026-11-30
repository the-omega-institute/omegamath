module
public import Init.Grind.Interactive
public import OmegaInit.Grind.Attr

public section
namespace Omega.Lean.Parser.Category
export _root_.Lean.Parser.Category («grind» grind_filter grind_ref)
end Omega.Lean.Parser.Category
namespace Omega.Lean.Parser.Tactic
export _root_.Lean.Parser.Tactic (anchor grindErase grindLemma grindLemmaMin grindParam)
end Omega.Lean.Parser.Tactic
namespace Omega.Lean.Parser.Tactic.Grind
export _root_.Lean.Parser.Tactic.Grind (ac allGoals anyGoals bvCheck bvDecide bvDecidePush bvNormalize bvTrace case cases casesNext casesTrace «done» exposeNames fail failIfSuccess finish finishTrace «first» «focus» grindAdmit grindExact_ grindFilter grindRepeat_ grindSeq grindSeq1Indented grindSeqBracketed grindStep grindTry_ grind_filter!_ grind_filter_ grind_ref_ grind_ref__1 «have» haveSilent instantiate «lia» linarith mbtc nestedTacticCore «next» paren renameI ring setConfig setOption showAsserted showCases showEqcs showFalse showGoals showLocalThms showState showTerm showTrue «skip» «sorry» symApply symByContra symCbv symDSimp symInternalize symInternalizeAll symIntro symIntroLight symIntros symIntrosLight symLetToHave symLiftLets symRw symSimp thm thmNs «use» withAnnotateState «grind_<;>_» «grind_filter(_)» «grind_filterGen!=_» «grind_filterGen<=_» «grind_filterGen<_» «grind_filterGen=_» «grind_filterGen>=_» «grind_filterGen>_» «grind_filterGen≤_» «grind_filterGen≥_» «grind_filter_&&_» «grind_filter_||_» «grind_ref__/__» «grind·_»)
end Omega.Lean.Parser.Tactic.Grind
namespace Omega.Lean.Parser.Tactic.Grind.grind
export _root_.Lean.Parser.Tactic.Grind.grind (quot)
end Omega.Lean.Parser.Tactic.Grind.grind
namespace Omega.Lean.Parser.Tactic.Grind.grind_filter
export _root_.Lean.Parser.Tactic.Grind.grind_filter (quot)
end Omega.Lean.Parser.Tactic.Grind.grind_filter
namespace Omega.Lean.Parser.Tactic.Grind.grind_ref
export _root_.Lean.Parser.Tactic.Grind.grind_ref (quot)
end Omega.Lean.Parser.Tactic.Grind.grind_ref

namespace Omega.Lean.Parser.Tactic.Grind
attribute [scoped grind_parser] _root_.Lean.Parser.Tactic.Grind.withAnnotateState
end Omega.Lean.Parser.Tactic.Grind
