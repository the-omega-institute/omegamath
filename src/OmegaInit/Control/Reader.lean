module
public import Init.Control.Reader
public import OmegaInit.Control.Except

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ReaderM ReaderT.failure ReaderT.instAlternativeOfMonad ReaderT.orElse ReaderT.tryFinally instMonadAttachReaderTOfMonad instMonadAttachReaderTOfMonad.match_1 instMonadControlReaderT)
end Omega
