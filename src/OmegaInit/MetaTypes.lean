module
public import Init.MetaTypes
public import OmegaInit.Core

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Meta.Command.ReduceConfig.mk.inj Lean.Meta.Command.ReduceConfig.mk.noConfusion Lean.Meta.Command.ReduceConfig.mk.sizeOf_spec Lean.Meta.DSimp.Config.mk.inj Lean.Meta.DSimp.Config.mk.noConfusion Lean.Meta.DSimp.Config.mk.sizeOf_spec Lean.Meta.DSimp.instBEqConfig.beq Lean.Meta.DSimp.instInhabitedConfig.default Lean.Meta.EtaStructMode.all.elim Lean.Meta.EtaStructMode.all.sizeOf_spec Lean.Meta.EtaStructMode.none.elim Lean.Meta.EtaStructMode.none.sizeOf_spec Lean.Meta.EtaStructMode.notClasses.elim Lean.Meta.EtaStructMode.notClasses.sizeOf_spec Lean.Meta.ExtractLetsConfig.mk.inj Lean.Meta.ExtractLetsConfig.mk.noConfusion Lean.Meta.ExtractLetsConfig.mk.sizeOf_spec Lean.Meta.LiftLetsConfig.mk.inj Lean.Meta.LiftLetsConfig.mk.noConfusion Lean.Meta.LiftLetsConfig.mk.sizeOf_spec Lean.Meta.Occurrences.all.elim Lean.Meta.Occurrences.all.sizeOf_spec Lean.Meta.Occurrences.neg.elim Lean.Meta.Occurrences.neg.inj Lean.Meta.Occurrences.neg.noConfusion Lean.Meta.Occurrences.neg.sizeOf_spec Lean.Meta.Occurrences.pos.elim Lean.Meta.Occurrences.pos.inj Lean.Meta.Occurrences.pos.noConfusion Lean.Meta.Occurrences.pos.sizeOf_spec Lean.Meta.Simp.Config.mk.inj Lean.Meta.Simp.Config.mk.noConfusion Lean.Meta.Simp.Config.mk.sizeOf_spec Lean.Meta.Simp.ConfigCtx.mk.inj Lean.Meta.Simp.ConfigCtx.mk.noConfusion Lean.Meta.Simp.ConfigCtx.mk.sizeOf_spec Lean.Meta.Simp.NormCastConfig.mk.inj Lean.Meta.Simp.NormCastConfig.mk.noConfusion Lean.Meta.Simp.NormCastConfig.mk.sizeOf_spec Lean.Meta.Simp.instBEqConfig.beq Lean.Meta.Simp.instInhabitedConfig.default Lean.Meta.TransparencyMode.all.elim Lean.Meta.TransparencyMode.all.sizeOf_spec Lean.Meta.TransparencyMode.default.elim Lean.Meta.TransparencyMode.default.sizeOf_spec Lean.Meta.TransparencyMode.implicit.elim Lean.Meta.TransparencyMode.implicit.sizeOf_spec Lean.Meta.TransparencyMode.instances.elim Lean.Meta.TransparencyMode.instances.sizeOf_spec Lean.Meta.TransparencyMode.none.elim Lean.Meta.TransparencyMode.none.sizeOf_spec Lean.Meta.TransparencyMode.reducible.elim Lean.Meta.TransparencyMode.reducible.sizeOf_spec Lean.Meta.instBEqEtaStructMode.beq Lean.Meta.instBEqOccurrences.beq Lean.Meta.instBEqTransparencyMode.beq Lean.Meta.instInhabitedEtaStructMode.default Lean.Meta.instInhabitedOccurrences.default Lean.Meta.instInhabitedTransparencyMode.default Lean.Module.mk.inj Lean.Module.mk.noConfusion Lean.Module.mk.sizeOf_spec Lean.NameGenerator.mk.inj Lean.NameGenerator.mk.noConfusion Lean.NameGenerator.mk.sizeOf_spec Lean.instInhabitedNameGenerator.default)
end Omega
namespace Omega.Lean
export _root_.Lean (Module NameGenerator instInhabitedNameGenerator)
end Omega.Lean
namespace Omega.Lean.Meta
export _root_.Lean.Meta (EtaStructMode ExtractLetsConfig LiftLetsConfig Occurrences TransparencyMode instBEqEtaStructMode instBEqOccurrences instBEqTransparencyMode instCoeListNatOccurrences instInhabitedEtaStructMode instInhabitedOccurrences instInhabitedTransparencyMode)
end Omega.Lean.Meta
namespace Omega.Lean.Meta.Command
export _root_.Lean.Meta.Command (ReduceConfig)
end Omega.Lean.Meta.Command
namespace Omega.Lean.Meta.Command.ReduceConfig
export _root_.Lean.Meta.Command.ReduceConfig (casesOn check ctorIdx ignoreStuckTC implicits mk noConfusion noConfusionType proofs rec recOn smartUnfolding transparency types)
end Omega.Lean.Meta.Command.ReduceConfig
namespace Omega.Lean.Meta.DSimp
export _root_.Lean.Meta.DSimp (Config instBEqConfig instInhabitedConfig)
end Omega.Lean.Meta.DSimp
namespace Omega.Lean.Meta.DSimp.Config
export _root_.Lean.Meta.DSimp.Config (autoUnfold beta casesOn ctorIdx decide eta etaStruct failIfUnchanged index instances iota locals mk noConfusion noConfusionType proj rec recOn unfoldPartialApp zeta zetaDelta zetaHave zetaUnused)
end Omega.Lean.Meta.DSimp.Config
namespace Omega.Lean.Meta.EtaStructMode
export _root_.Lean.Meta.EtaStructMode (all casesOn ctorElim ctorElimType ctorIdx noConfusion noConfusionType none notClasses rec recOn)
end Omega.Lean.Meta.EtaStructMode
namespace Omega.Lean.Meta.ExtractLetsConfig
export _root_.Lean.Meta.ExtractLetsConfig (casesOn ctorIdx descend implicits lift merge mk noConfusion noConfusionType onlyGivenNames preserveBinderNames proofs rec recOn types underBinder useContext usedOnly)
end Omega.Lean.Meta.ExtractLetsConfig
namespace Omega.Lean.Meta.LiftLetsConfig
export _root_.Lean.Meta.LiftLetsConfig (casesOn ctorIdx mk noConfusion noConfusionType rec recOn toExtractLetsConfig)
end Omega.Lean.Meta.LiftLetsConfig
namespace Omega.Lean.Meta.Occurrences
export _root_.Lean.Meta.Occurrences (all casesOn ctorElim ctorElimType ctorIdx neg noConfusion noConfusionType pos rec recOn)
end Omega.Lean.Meta.Occurrences
namespace Omega.Lean.Meta.Simp
export _root_.Lean.Meta.Simp (Config ConfigCtx NormCastConfig defaultMaxSteps instBEqConfig instInhabitedConfig neutralConfig)
end Omega.Lean.Meta.Simp
namespace Omega.Lean.Meta.Simp.Config
export _root_.Lean.Meta.Simp.Config (arith autoUnfold beta bitVecOfNat casesOn catchRuntime congrConsts contextual ctorIdx decide dsimp eta etaStruct failIfUnchanged ground implicitDefEqProofs index instances iota letToHave locals maxDischargeDepth maxSteps maxSuggestions memoize mk noConfusion noConfusionType proj rec recOn singlePass suggestions unfoldPartialApp warnExponents zeta zetaDelta zetaHave zetaUnused)
end Omega.Lean.Meta.Simp.Config
namespace Omega.Lean.Meta.Simp.ConfigCtx
export _root_.Lean.Meta.Simp.ConfigCtx (casesOn ctorIdx mk noConfusion noConfusionType rec recOn toConfig)
end Omega.Lean.Meta.Simp.ConfigCtx
namespace Omega.Lean.Meta.Simp.NormCastConfig
export _root_.Lean.Meta.Simp.NormCastConfig (casesOn ctorIdx mk noConfusion noConfusionType rec recOn toConfig)
end Omega.Lean.Meta.Simp.NormCastConfig
namespace Omega.Lean.Meta.TransparencyMode
export _root_.Lean.Meta.TransparencyMode (all casesOn ctorElim ctorElimType ctorIdx default implicit instances noConfusion noConfusionType none rec recOn reducible)
end Omega.Lean.Meta.TransparencyMode
namespace Omega.Lean.Module
export _root_.Lean.Module (casesOn commands ctorIdx header mk noConfusion noConfusionType rec recOn)
end Omega.Lean.Module
namespace Omega.Lean.NameGenerator
export _root_.Lean.NameGenerator (casesOn ctorIdx idx mk namePrefix noConfusion noConfusionType rec recOn)
end Omega.Lean.NameGenerator
