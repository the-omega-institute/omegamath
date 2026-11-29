module
public import Init.Internal.Order.MonadTail
public import OmegaInit.Internal.Order.Basic
public import OmegaInit.Control.Except
public import OmegaInit.Control.Option
public import OmegaInit.Control.State

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Order
export _root_.Lean.Order (MonadTail instMonadTailExceptT instMonadTailOptionT)
end Omega.Lean.Order
namespace Omega.Lean.Order.MonadTail
export _root_.Lean.Order.MonadTail (bind_mono_right casesOn ctorIdx instCCPO mk noConfusion noConfusionType rec recOn)
end Omega.Lean.Order.MonadTail
namespace Omega
export _root_ (Lean.Order.MonadTail.mk.noConfusion ReaderT.bind.eq_1 StateT.bind.eq_1)
end Omega
