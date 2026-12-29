module
public import Init.System.Promise
public import OmegaInit.System.IO

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (IO.Promise IO.instNonemptyPromise)
end Omega
namespace Omega.IO.Promise
export _root_.IO.Promise (casesOn ctorIdx isResolved new noConfusion noConfusionType rec recOn resolve result? resultD)
end Omega.IO.Promise
