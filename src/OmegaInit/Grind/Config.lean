module
public import Init.Grind.Config
public import OmegaInit.Core

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Grind.Config.mk.inj Lean.Grind.Config.mk.noConfusion Lean.Grind.Config.mk.sizeOf_spec Lean.Grind.ConfigInteractive.mk.inj Lean.Grind.ConfigInteractive.mk.noConfusion Lean.Grind.ConfigInteractive.mk.sizeOf_spec Lean.Grind.CutsatConfig.mk.inj Lean.Grind.CutsatConfig.mk.noConfusion Lean.Grind.CutsatConfig.mk.sizeOf_spec Lean.Grind.GrobnerConfig.mk.inj Lean.Grind.GrobnerConfig.mk.noConfusion Lean.Grind.GrobnerConfig.mk.sizeOf_spec Lean.Grind.LinarithConfig.mk.inj Lean.Grind.LinarithConfig.mk.noConfusion Lean.Grind.LinarithConfig.mk.sizeOf_spec Lean.Grind.NoopConfig.mk.inj Lean.Grind.NoopConfig.mk.noConfusion Lean.Grind.NoopConfig.mk.sizeOf_spec Lean.Grind.OrderConfig.mk.inj Lean.Grind.OrderConfig.mk.noConfusion Lean.Grind.OrderConfig.mk.sizeOf_spec Lean.Grind.instBEqConfig.beq Lean.Grind.instInhabitedConfig.default)
end Omega
namespace Omega.Lean.Grind
export _root_.Lean.Grind (Config ConfigInteractive CutsatConfig GrobnerConfig LinarithConfig NoopConfig OrderConfig instBEqConfig instInhabitedConfig)
end Omega.Lean.Grind
namespace Omega.Lean.Grind.Config
export _root_.Lean.Grind.Config (abstractProof ac acSteps canonHeartbeats casesOn clean ctorIdx detailed ematch etaStruct exp ext extAll funCC funext gen genLocal hom inj instances lax lia liaSteps linarith locals lookahead markInstances matchEqs maxSuggestions mbtc min mk noConfusion noConfusionType order qlia rec recOn reducible revert ring ringMaxDegree ringSteps splitImp splitIndPred splitIte splitMatch splits suggestions trace useSorry verbose zeta zetaDelta)
end Omega.Lean.Grind.Config
namespace Omega.Lean.Grind.ConfigInteractive
export _root_.Lean.Grind.ConfigInteractive (casesOn ctorIdx mk noConfusion noConfusionType rec recOn toConfig)
end Omega.Lean.Grind.ConfigInteractive
namespace Omega.Lean.Grind.CutsatConfig
export _root_.Lean.Grind.CutsatConfig (casesOn ctorIdx mk noConfusion noConfusionType rec recOn toNoopConfig)
end Omega.Lean.Grind.CutsatConfig
namespace Omega.Lean.Grind.GrobnerConfig
export _root_.Lean.Grind.GrobnerConfig (casesOn ctorIdx mk noConfusion noConfusionType rec recOn toNoopConfig)
end Omega.Lean.Grind.GrobnerConfig
namespace Omega.Lean.Grind.LinarithConfig
export _root_.Lean.Grind.LinarithConfig (casesOn ctorIdx mk noConfusion noConfusionType rec recOn toNoopConfig)
end Omega.Lean.Grind.LinarithConfig
namespace Omega.Lean.Grind.NoopConfig
export _root_.Lean.Grind.NoopConfig (casesOn ctorIdx mk noConfusion noConfusionType rec recOn toConfig)
end Omega.Lean.Grind.NoopConfig
namespace Omega.Lean.Grind.OrderConfig
export _root_.Lean.Grind.OrderConfig (casesOn ctorIdx mk noConfusion noConfusionType rec recOn toNoopConfig)
end Omega.Lean.Grind.OrderConfig
