module
public import Init.Data.LawfulHashable
public import OmegaInit.Core

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (LawfulHashable hash_eq instLawfulHashableOfLawfulBEq)
end Omega
namespace Omega.LawfulHashable
export _root_.LawfulHashable (casesOn hash_eq mk rec recOn)
end Omega.LawfulHashable
