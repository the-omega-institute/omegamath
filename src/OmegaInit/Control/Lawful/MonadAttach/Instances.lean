module
public import Init.Control.Lawful.MonadAttach.Instances
public import OmegaInit.Control.EState
public import OmegaInit.Control.Lawful.Basic
public import OmegaInit.Control.Reader
public import OmegaInit.Control.State
public import OmegaInit.Ext

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (EStateM.map.eq_1 EStateM.run.eq_1 ExceptT.map.eq_1 ExceptT.mk.eq_1 ReaderT.run.eq_1 StateT.eq_1 StateT.map.eq_1 StateT.run.eq_1 instLawfulMonadAttachExcept instWeaklyLawfulMonadAttachExcept instWeaklyLawfulMonadAttachOfLawfulMonad)
end Omega
