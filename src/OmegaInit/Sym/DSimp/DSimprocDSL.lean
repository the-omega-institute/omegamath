module
public import Init.Sym.DSimp.DSimprocDSL
public import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Parser.Category
export _root_.Lean.Parser.Category (sym_dsimp_field sym_dsimproc)
end Omega.Lean.Parser.Category
namespace Omega.Lean.Parser.Command
export _root_.Lean.Parser.Command (registerSymDSimp symDSimpFieldMaxSteps symDSimpFieldPost symDSimpFieldPre)
end Omega.Lean.Parser.Command
namespace Omega.Lean.Parser.Command.sym_dsimp_field
export _root_.Lean.Parser.Command.sym_dsimp_field (quot)
end Omega.Lean.Parser.Command.sym_dsimp_field
namespace Omega.Lean.Parser.Sym.DSimp
export _root_.Lean.Parser.Sym.DSimp (andThen beta dsimprocParen ground none orElse proj reduceMatch zeta zetaDelta)
end Omega.Lean.Parser.Sym.DSimp
namespace Omega.Lean.Parser.Sym.DSimp.sym_dsimproc
export _root_.Lean.Parser.Sym.DSimp.sym_dsimproc (quot)
end Omega.Lean.Parser.Sym.DSimp.sym_dsimproc
