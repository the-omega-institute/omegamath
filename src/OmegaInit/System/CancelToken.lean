module
public import Init.System.CancelToken
public import OmegaInit.System.Promise

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (IO.CancelToken IO.instNonemptyCancelToken)
end Omega
namespace Omega.IO.CancelToken
export _root_.IO.CancelToken (casesOn ctorIdx isSet new noConfusion noConfusionType onSet rec recOn set)
end Omega.IO.CancelToken
