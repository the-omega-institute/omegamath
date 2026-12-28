module
public import Init.Sym.Simp.SimprocDSL
public import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Parser.Category
export _root_.Lean.Parser.Category (sym_discharger sym_simp_field sym_simproc)
end Omega.Lean.Parser.Category
namespace Omega.Lean.Parser.Command
export _root_.Lean.Parser.Command (registerSymSimp symSimpFieldMaxDischargeDepth symSimpFieldMaxSteps symSimpFieldPost symSimpFieldPre)
end Omega.Lean.Parser.Command
namespace Omega.Lean.Parser.Command.sym_simp_field
export _root_.Lean.Parser.Command.sym_simp_field (quot)
end Omega.Lean.Parser.Command.sym_simp_field
namespace Omega.Lean.Parser.Sym.Simp
export _root_.Lean.Parser.Sym.Simp (andThen arrowTelescope control dischGrind dischNone dischParen dischSelf ground none orElse rewriteInline rewriteSet self simprocParen telescope)
end Omega.Lean.Parser.Sym.Simp
namespace Omega.Lean.Parser.Sym.Simp.sym_discharger
export _root_.Lean.Parser.Sym.Simp.sym_discharger (quot)
end Omega.Lean.Parser.Sym.Simp.sym_discharger
namespace Omega.Lean.Parser.Sym.Simp.sym_simproc
export _root_.Lean.Parser.Sym.Simp.sym_simproc (quot)
end Omega.Lean.Parser.Sym.Simp.sym_simproc
