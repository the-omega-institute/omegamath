module
public import Init.Control.EState
public import OmegaInit.Control.State
public import OmegaInit.Data.ToString.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (EStateM.fromStateM EStateM.instMonadAttach EStateM.instMonadAttach.match_1 EStateM.instMonadFinally EStateM.instReprResult EStateM.instReprResult.match_1 EStateM.instToStringResult EStateM.instToStringResult.match_1 EStateM.orElse')
end Omega
