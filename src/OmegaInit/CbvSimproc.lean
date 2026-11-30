module
public import Init.CbvSimproc
public meta import OmegaInit.Data.ToString.Name
public import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Parser
export _root_.Lean.Parser (cbvSimprocEval cbvSimprocPattern cbvSimprocPatternBuiltin «command_Builtin_cbv_simproc_decl_(_):=_» «command_Cbv_simproc_decl_(_):=_» «command__Builtin_cbv_simproc____(_):=_» «command__Cbv_simproc____(_):=_»)
end Omega.Lean.Parser
namespace Omega.Lean.Parser.Attr
export _root_.Lean.Parser.Attr (cbvSimprocAttr cbvSimprocBuiltinAttr)
end Omega.Lean.Parser.Attr
