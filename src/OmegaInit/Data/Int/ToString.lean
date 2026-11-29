module
public import Init.Data.Int.ToString
public import OmegaInit.Data.ToString.Extra

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Int
export _root_.Int (repr_eq_if repr_eq_ite toString_eq_repr)
end Omega.Int
