module
public import Init.Data.Array.Int
public import OmegaInit.Data.Array.MinMax
public import OmegaInit.Data.List.Int.Prod
public import OmegaInit.Data.List.Int.Sum

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.max.congr_simp List.min.congr_simp)
end Omega
namespace Omega.Array
export _root_.Array (le_sum_div_length_of_min?_eq_some_int min_le_sum_div_length_int min_mul_length_le_sum_int mul_length_le_sum_of_min?_eq_some_int prod_append_int prod_eq_foldl_int prod_replicate_int prod_reverse_int sum_append_int sum_div_length_le_max_int sum_div_length_le_max_of_max?_eq_some_int sum_eq_foldl_int sum_le_max_mul_length_int sum_le_max_mul_length_of_max?_eq_some_int sum_replicate_int sum_reverse_int)
end Omega.Array
