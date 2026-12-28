module
public import Init.Control.Except
public import OmegaInit.Control.Basic
public import OmegaInit.Control.Id

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Except.map.eq_1 Except.map.eq_2 Except.map.match_1 Except.toBool.match_1 ExceptT ExceptT.adapt ExceptT.bind ExceptT.bindCont ExceptT.bindCont.match_1 ExceptT.finally ExceptT.finally.match_1 ExceptT.finally.match_3 ExceptT.instMonad ExceptT.instMonadFunctor ExceptT.instMonadLift ExceptT.instMonadLiftExcept ExceptT.lift ExceptT.map ExceptT.mk ExceptT.pure ExceptT.run ExceptT.runCatch ExceptT.runK ExceptT.tryCatch Id.finally MonadFinally MonadFinally.mk.noConfusion instInhabitedExceptTOfMonad instMonadAttachExcept instMonadAttachExceptTOfMonad instMonadAttachExceptTOfMonad.match_1 instMonadAttachExceptTOfMonad.match_3 instMonadControlExceptTOfMonad instMonadExceptOfExcept instMonadExceptOfExceptT instMonadExceptOfExceptTOfMonad liftExcept observing tryFinally tryFinally')
end Omega
namespace Omega.Except
export _root_.Except (bind instMonad isOk map mapError orElseLazy pure toBool toOption tryCatch)
end Omega.Except
namespace Omega.MonadExcept
export _root_.MonadExcept (orelse')
end Omega.MonadExcept
namespace Omega.MonadFinally
export _root_.MonadFinally (casesOn ctorIdx mk noConfusion noConfusionType rec recOn tryFinally')
end Omega.MonadFinally
