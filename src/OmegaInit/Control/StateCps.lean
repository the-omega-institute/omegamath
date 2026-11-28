module
public import Init.Control.StateCps
public import OmegaInit.Control.Lawful.Basic
public import OmegaInit.Ext

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (StateCpsT StateCpsT.instLawfulMonad StateCpsT.instMonad StateCpsT.instMonadAttach StateCpsT.instMonadLiftOfMonad StateCpsT.instMonadStateOf StateCpsT.instMonadStateOf.match_1 StateCpsT.lift StateCpsT.run StateCpsT.run' StateCpsT.run'_eq StateCpsT.runK StateCpsT.runK_bind_get StateCpsT.runK_bind_lift StateCpsT.runK_bind_modify StateCpsT.runK_bind_pure StateCpsT.runK_bind_set StateCpsT.runK_get StateCpsT.runK_lift StateCpsT.runK_modify StateCpsT.runK_monadLift StateCpsT.runK_pure StateCpsT.runK_set StateCpsT.run_eq)
end Omega
