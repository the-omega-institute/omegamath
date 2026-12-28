module
public import Init.Data.Dyadic.Inv
public import OmegaInit.Data.Dyadic.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Dyadic.invAtPrec.match_1)
end Omega
namespace Omega.Dyadic
export _root_.Dyadic (divAtPrec divAtPrec_mul_le divAtPrec_sub_mul_lt_mul_invAtPrec eq_divAtPrec eq_invAtPrec eq_toDyadic_of_precision_le invAtPrec invAtPrec_eq_divAtPrec_one invAtPrec_mul_le_one lt_divAtPrec_add_inc_mul mul_invAtPrec_lt_divAtPrec_add one_lt_invAtPrec_add_inc_mul)
end Omega.Dyadic
