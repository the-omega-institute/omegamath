module
public import Init.Control.ExceptCps
public import OmegaInit.Control.Lawful.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ExceptCpsT ExceptCpsT.instInhabited ExceptCpsT.instLawfulMonad ExceptCpsT.instMonad ExceptCpsT.instMonadAttach ExceptCpsT.instMonadExceptOf ExceptCpsT.instMonadLiftOfMonad ExceptCpsT.lift ExceptCpsT.lift.eq_1 ExceptCpsT.run ExceptCpsT.runCatch ExceptCpsT.runCatch.eq_1 ExceptCpsT.runCatch_bind_lift ExceptCpsT.runCatch_bind_throw ExceptCpsT.runCatch_lift ExceptCpsT.runCatch_pure ExceptCpsT.runCatch_throw ExceptCpsT.runK ExceptCpsT.runK_bind_lift ExceptCpsT.runK_lift ExceptCpsT.runK_pure ExceptCpsT.runK_throw ExceptCpsT.run_bind_lift ExceptCpsT.run_bind_throw ExceptCpsT.run_lift ExceptCpsT.run_pure ExceptCpsT.run_throw ExceptCpsT.throw_bind)
end Omega
