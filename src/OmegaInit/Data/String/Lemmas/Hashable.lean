module
public import Init.Data.String.Lemmas.Hashable
public import OmegaInit.Data.LawfulHashable
public import OmegaInit.Data.String.Slice

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (hash_eq)
end Omega.String
namespace Omega.String.Slice
export _root_.String.Slice (hash_eq instLawfulHashable)
end Omega.String.Slice
