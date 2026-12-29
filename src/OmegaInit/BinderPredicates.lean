module
public import Init.BinderPredicates
public import OmegaInit.Core
public meta import OmegaInit.Notation
public meta import OmegaInit.Prelude
public import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean
export _root_.Lean («binderPred<_» «binderPred>_» «binderPred∈_» «binderPred∉_» «binderPred≠_» «binderPred≤_» «binderPred≥_» «binderPred⊂_» «binderPred⊃_» «binderPred⊆_» «binderPred⊇_» «termSatisfies_binder_pred%__» «term∀__,_» «term∃__,_»)
end Omega.Lean
namespace Omega.Lean.Parser.Category
export _root_.Lean.Parser.Category (binderPred)
end Omega.Lean.Parser.Category
namespace Omega.Lean.binderPred
export _root_.Lean.binderPred (quot)
end Omega.Lean.binderPred
