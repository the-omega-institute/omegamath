module
public import Init.Meta.Defs
public import OmegaInit.Data.Array.Basic
public import OmegaInit.MetaTypes

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Meta.ApplyNewGoals.all.elim Lean.Meta.ApplyNewGoals.nonDependentFirst.elim Lean.Meta.ApplyNewGoals.nonDependentOnly.elim)
end Omega
namespace Omega.Lean
export _root_.Lean (idBeginEscape idEndEscape isIdEndEscape isIdFirst isIdFirstAscii isIdRest isIdRestAscii isLetterLike isNumericSubscript isSubScriptAlnum mkCIdentFrom)
end Omega.Lean
namespace Omega.Lean.Meta
export _root_.Lean.Meta (ApplyNewGoals)
end Omega.Lean.Meta
namespace Omega.Lean.Meta.ApplyNewGoals
export _root_.Lean.Meta.ApplyNewGoals (all casesOn ctorElim ctorElimType ctorIdx noConfusion noConfusionType nonDependentFirst nonDependentOnly rec recOn)
end Omega.Lean.Meta.ApplyNewGoals
namespace Omega.Lean.Name
export _root_.Lean.Name (getRoot isInaccessibleUserName)
end Omega.Lean.Name
namespace Omega.Lean.Syntax
export _root_.Lean.Syntax (Ident isNone)
end Omega.Lean.Syntax

namespace Omega.Lean
export _root_.Lean (Quote instQuoteStringStrLitKind instQuoteNatNumLitKind instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil instQuoteNameMkStr1 mkCIdent mkIdent quoteNameMk)
end Omega.Lean
namespace Omega.Lean.Quote
export _root_.Lean.Quote (mk quote rec recOn casesOn)
end Omega.Lean.Quote
namespace Omega.Lean.Syntax
export _root_.Lean.Syntax (Term NumLit StrLit NameLit mkApp mkCApp mkLit mkNameLit mkNumLit mkStrLit)
end Omega.Lean.Syntax
namespace Omega.Lean.TSyntax
export _root_.Lean.TSyntax (getId instCoeNumLitTerm instCoeStrLitTerm)
end Omega.Lean.TSyntax

namespace Omega.Lean
export _root_.Lean (mkOptionalNode)
end Omega.Lean
namespace Omega.Lean.Name
export _root_.Lean.Name (appendAfter modifyBase)
end Omega.Lean.Name
namespace Omega.Array
export _root_.Array (getSepElems)
end Omega.Array
namespace Omega.Lean.Syntax.TSepArray
export _root_.Lean.Syntax.TSepArray (getElems)
end Omega.Lean.Syntax.TSepArray
