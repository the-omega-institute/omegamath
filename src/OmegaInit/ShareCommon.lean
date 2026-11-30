module
public import Init.ShareCommon
public import OmegaInit.Control.State
public import OmegaInit.Data.UInt.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (MonadShareCommon MonadShareCommon.mk.noConfusion ShareCommon.Object.eq ShareCommon.Object.hash ShareCommon.Object.ptrEq ShareCommon.Object.ptrHash ShareCommon.State.mk ShareCommon.State.shareCommon ShareCommon.StateFactory.get ShareCommon.StateFactory.mk ShareCommon.StateFactory.mkImpl ShareCommon.StateFactoryBuilder.mk.inj ShareCommon.StateFactoryBuilder.mk.noConfusion ShareCommon.StateFactoryBuilder.mk.sizeOf_spec ShareCommon.StateFactoryImpl.mk.inj ShareCommon.StateFactoryImpl.mk.noConfusion ShareCommon.StateFactoryImpl.mk.sizeOf_spec ShareCommonM ShareCommonM.run ShareCommonT ShareCommonT.monadShareCommon ShareCommonT.run ShareCommonT.withShareCommon shareCommonM withShareCommon)
end Omega
namespace Omega.MonadShareCommon
export _root_.MonadShareCommon (casesOn ctorIdx mk noConfusion noConfusionType rec recOn withShareCommon)
end Omega.MonadShareCommon
namespace Omega.ShareCommon
export _root_.ShareCommon (Object State StateFactory StateFactoryBuilder StateFactoryImpl StateFactoryPointed StatePointed instInhabitedState instNonemptyState instNonemptyStateFactory mkStateImpl shareCommon')
end Omega.ShareCommon
namespace Omega.ShareCommon.StateFactoryBuilder
export _root_.ShareCommon.StateFactoryBuilder (Map Set casesOn ctorIdx mapFind? mapInsert mk mkMap mkSet noConfusion noConfusionType rec recOn setFind? setInsert)
end Omega.ShareCommon.StateFactoryBuilder
namespace Omega.ShareCommon.StateFactoryImpl
export _root_.ShareCommon.StateFactoryImpl (Map Set casesOn ctorIdx mapFind? mapInsert mk mkState noConfusion noConfusionType rec recOn setFind? setInsert)
end Omega.ShareCommon.StateFactoryImpl
