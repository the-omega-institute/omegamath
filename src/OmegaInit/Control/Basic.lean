module
public import Init.Control.Basic
public import OmegaInit.Core

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Alternative Alternative.mk.noConfusion ForInStep.value.match_1 ForM ForM.mk.noConfusion MonadControl MonadControl.mk.noConfusion MonadControlT MonadControlT.mk.noConfusion ToBool ToBool.mk.noConfusion andM bool bool.match_1 control controlAt forIn_eq_forIn' forM guard instForInOfForIn' instMonadControlTOfMonadControl instMonadControlTOfPure instOrElseOfAlternative instToBoolBool notM optional orM «term_<&&>_» «term_<&>_» «term_<=<_» «term_<||>_» «term_=<<_» «term_>=>_»)
end Omega
namespace Omega.Alternative
export _root_.Alternative (casesOn ctorIdx failure mk noConfusion noConfusionType orElse rec recOn toApplicative)
end Omega.Alternative
namespace Omega.Bind
export _root_.Bind (bindLeft kleisliLeft kleisliRight)
end Omega.Bind
namespace Omega.ForInStep
export _root_.ForInStep (value value_done value_yield)
end Omega.ForInStep
namespace Omega.ForM
export _root_.ForM (casesOn ctorIdx forM mk noConfusion noConfusionType rec recOn)
end Omega.ForM
namespace Omega.Functor
export _root_.Functor (discard mapRev)
end Omega.Functor
namespace Omega.MonadControl
export _root_.MonadControl (casesOn ctorIdx liftWith mk noConfusion noConfusionType rec recOn restoreM stM)
end Omega.MonadControl
namespace Omega.MonadControlT
export _root_.MonadControlT (casesOn ctorIdx liftWith mk noConfusion noConfusionType rec recOn restoreM stM)
end Omega.MonadControlT
namespace Omega.ToBool
export _root_.ToBool (casesOn ctorIdx mk noConfusion noConfusionType rec recOn toBool)
end Omega.ToBool
