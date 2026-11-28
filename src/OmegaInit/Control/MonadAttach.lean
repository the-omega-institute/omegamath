module
public import Init.Control.MonadAttach
public import OmegaInit.Core

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (LawfulMonadAttach MonadAttach MonadAttach.mk.noConfusion WeaklyLawfulMonadAttach)
end Omega
namespace Omega.LawfulMonadAttach
export _root_.LawfulMonadAttach (canReturn_map_imp casesOn mk rec recOn toWeaklyLawfulMonadAttach)
end Omega.LawfulMonadAttach
namespace Omega.MonadAttach
export _root_.MonadAttach (CanReturn attach casesOn ctorIdx mk noConfusion noConfusionType pbind rec recOn trivial)
end Omega.MonadAttach
namespace Omega.WeaklyLawfulMonadAttach
export _root_.WeaklyLawfulMonadAttach (casesOn map_attach mk rec recOn)
end Omega.WeaklyLawfulMonadAttach
