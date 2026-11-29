module
public import Init.System.ST
public import OmegaInit.Core

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ST ST.Out ST.bind ST.pure Void Void.instNonempty Void.nonemptyType)
end Omega
namespace Omega.ST.Out
export _root_.ST.Out (casesOn mk rec recOn state val)
end Omega.ST.Out
