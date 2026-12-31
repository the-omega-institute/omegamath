module
public import Init.Omega.Logic
public import OmegaInit.Core
public import OmegaInit.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Omega
export _root_.Lean.Omega (and_not_not_of_not_or ite_disjunction)
end Omega.Lean.Omega
namespace Omega.Lean.Omega.Decidable
export _root_.Lean.Omega.Decidable (and_not_of_not_imp and_not_or_not_and_of_not_iff and_or_not_and_not_of_iff not_iff_iff_and_not_or_not_and or_not_not_of_not_and)
end Omega.Lean.Omega.Decidable
