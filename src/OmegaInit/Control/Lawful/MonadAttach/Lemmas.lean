module
public import Init.Control.Lawful.MonadAttach.Lemmas
public import OmegaInit.Classical
public import OmegaInit.Control.Lawful.Basic
public import OmegaInit.Control.Lawful.MonadLift.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.LawfulMonadAttach
export _root_.LawfulMonadAttach (canReturn_map_imp' eq_of_canReturn_pure)
end Omega.LawfulMonadAttach
namespace Omega.MonadAttach
export _root_.MonadAttach (attach_bind_eq_pbind)
end Omega.MonadAttach
