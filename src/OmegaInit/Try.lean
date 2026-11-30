module
public import Init.Try
public import OmegaInit.Tactics

public section
namespace Omega.Lean.Try
export _root_.Lean.Try (Config instInhabitedConfig Marker markerUnexpander)
end Omega.Lean.Try
namespace Omega.Lean.Try.Config
export _root_.Lean.Try.Config (mk rec recOn casesOn ctorIdx noConfusionType noConfusion main name targetOnly max missing only harder merge wrapWithBy)
end Omega.Lean.Try.Config
namespace Omega.Lean.Try.Config.mk
export _root_.Lean.Try.Config.mk (noConfusion)
end Omega.Lean.Try.Config.mk
namespace Omega.Lean.Try.instInhabitedConfig
export _root_.Lean.Try.instInhabitedConfig (default)
end Omega.Lean.Try.instInhabitedConfig
namespace Omega.Lean.Parser.Tactic
export _root_.Lean.Parser.Tactic (tryTrace tryTraceWith attemptAll attemptAllPar firstPar tryResult)
end Omega.Lean.Parser.Tactic
namespace Omega.Lean.Parser.Command
export _root_.Lean.Parser.Command (registerTryTactic)
end Omega.Lean.Parser.Command
namespace Omega
export _root_ («tactic∎» «term∎»)
end Omega
