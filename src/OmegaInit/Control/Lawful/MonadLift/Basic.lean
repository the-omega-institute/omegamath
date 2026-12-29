module
public import Init.Control.Lawful.MonadLift.Basic
public import OmegaInit.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (LawfulMonadLift LawfulMonadLiftT monadLift_bind monadLift_pure)
end Omega
namespace Omega.LawfulMonadLift
export _root_.LawfulMonadLift (casesOn mk monadLift_bind monadLift_pure rec recOn)
end Omega.LawfulMonadLift
namespace Omega.LawfulMonadLiftT
export _root_.LawfulMonadLiftT (casesOn mk monadLift_bind monadLift_pure rec recOn)
end Omega.LawfulMonadLiftT
