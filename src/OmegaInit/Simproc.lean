module
public import Init.Simproc
public meta import OmegaInit.Data.ToString.Name
public import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Parser
export _root_.Lean.Parser (simprocPattern simprocPatternBuiltin «command_Builtin_dsimproc_decl_(_):=_» «command_Builtin_simproc_decl_(_):=_» «command_Dsimproc_decl_(_):=_» «command_Simproc_decl_(_):=_» «command__Builtin_dsimproc__[_]_(_):=_» «command__Builtin_simproc__[_]_(_):=_» «command__Dsimproc__[_]_(_):=_» «command__Simproc__[_]_(_):=_»)
end Omega.Lean.Parser
namespace Omega.Lean.Parser.Attr
export _root_.Lean.Parser.Attr (sevalprocAttr sevalprocBuiltinAttr simprocAttr simprocBuiltinAttr)
end Omega.Lean.Parser.Attr
