module
public import Init.Data.String.Lemmas.Length
public import OmegaInit.Data.String.Length
public import OmegaInit.Data.String.Modify

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (length_eq_zero_iff length_join length_map)
end Omega.String
