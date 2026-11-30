module
public import Init.Try
public import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Try.Config.mk.noConfusion Lean.Try.instInhabitedConfig.default «tactic∎» «term∎»)
end Omega
namespace Omega.Lean.Parser.Command
export _root_.Lean.Parser.Command (registerTryTactic)
end Omega.Lean.Parser.Command
namespace Omega.Lean.Parser.Tactic
export _root_.Lean.Parser.Tactic (attemptAll attemptAllPar firstPar tryResult tryTrace tryTraceWith)
end Omega.Lean.Parser.Tactic
namespace Omega.Lean.Try
export _root_.Lean.Try (Config Marker instInhabitedConfig markerUnexpander)
end Omega.Lean.Try
namespace Omega.Lean.Try.Config
export _root_.Lean.Try.Config (casesOn ctorIdx harder main max merge missing mk name noConfusion noConfusionType only rec recOn targetOnly wrapWithBy)
end Omega.Lean.Try.Config
