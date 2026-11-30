module
public import Init.Data.Vector.Int
public import OmegaInit.Data.Vector.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Vector
export _root_.Vector (prod_append_int prod_eq_foldl_int prod_replicate_int prod_reverse_int sum_append_int sum_eq_foldl_int sum_replicate_int sum_reverse_int)
end Omega.Vector
