module
public import Init.Control.Lawful.MonadLift.Lemmas
public import OmegaInit.Control.Lawful.Basic
public import OmegaInit.Control.Lawful.MonadLift.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (liftM_bind liftM_pure liftM_seqRight monadLift_seqRight)
end Omega
