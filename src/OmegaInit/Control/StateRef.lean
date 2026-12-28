module
public import Init.Control.StateRef
public import OmegaInit.Control.Reader
public import OmegaInit.System.ST

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (StateRefT' StateRefT'.instAlternativeOfMonad StateRefT'.instMonad StateRefT'.instMonadAttachOfMonad StateRefT'.instMonadExceptOf StateRefT'.instMonadFunctor StateRefT'.instMonadLift StateRefT'.lift StateRefT'.run StateRefT'.run' StateRefT'.set instMonadControlStateRefT' instMonadFinallyStateRefT')
end Omega
