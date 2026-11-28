module
public import Init.Data.List.Lex
public import OmegaInit.Data.List.Basic
public import OmegaInit.Data.List.Lemmas
public import OmegaInit.Data.Order.Lemmas
public import OmegaInit.Data.BEq
public import OmegaInit.Data.Bool
public import OmegaInit.GetElem
public import OmegaInit.PropLemmas

public section

namespace Omega.List
export _root_.List (append_left_le append_left_lt cons_lex_cons_iff cons_lt_cons_iff cons_lt_cons_self instAsymmLt instReflLeOfIrreflLt instTransLeOfIsLinearOrderOfLawfulOrderLT instTransLt le_append_left le_nil le_of_cons_le_cons le_of_lt le_refl le_trans lex_asymm lex_eq_decide_lex lex_eq_false_iff_exists lex_eq_false_iff_ge lex_eq_false_iff_not_lex lex_eq_true_iff_exists lex_eq_true_iff_lex lex_eq_true_iff_lt lex_irrefl lex_lt lex_trans ltIrrefl lt_asymm lt_iff_exists lt_irrefl lt_trans map_le map_lt nil_le nil_lex_cons' nil_lt_cons not_cons_lex_cons_iff not_lex_lt not_lex_nil not_lt not_lt_iff_ge not_lt_nil not_lt_of_cons_le_cons not_nil_lex_iff)
end Omega.List

namespace Omega.List.IsPrefix
export _root_.List.IsPrefix (le)
end Omega.List.IsPrefix

namespace Omega.List.lex
export _root_.List.lex (eq_1 eq_2 eq_3 eq_def)
end Omega.List.lex
