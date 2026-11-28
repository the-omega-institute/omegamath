module
public import Init.Control.State
public import OmegaInit.Control.Except

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (StateM StateT StateT.bind StateT.bind.match_1 StateT.failure StateT.get StateT.instAlternative StateT.instMonad StateT.instMonadExceptOf StateT.instMonadFunctor StateT.instMonadLift StateT.lift StateT.map StateT.mk StateT.modifyGet StateT.monadControl StateT.orElse StateT.pure StateT.run StateT.run' StateT.set StateT.tryFinally StateT.tryFinally.match_1 StateT.tryFinally.match_3 instMonadAttachStateTOfMonad instMonadAttachStateTOfMonad.match_1 instMonadStateOfStateTOfMonad)
end Omega
namespace Omega.ForM
export _root_.ForM (forIn)
end Omega.ForM
