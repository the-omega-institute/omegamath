module
public import Init.System.IOError
public import OmegaInit.Data.ToString.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (IO.Error)
end Omega
namespace Omega.IO.Error
export _root_.IO.Error (alreadyExists casesOn hardwareFault illegalOperation inappropriateType interrupted invalidArgument noFileOrDirectory noSuchThing otherError permissionDenied protocolError rec recOn resourceBusy resourceExhausted resourceVanished timeExpired unexpectedEof unsatisfiedConstraints unsupportedOperation userError)
end Omega.IO.Error
