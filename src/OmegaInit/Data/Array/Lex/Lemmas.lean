module
public import Init.Data.Array.Lex.Lemmas
public import OmegaInit.Data.Array.Lex.Basic
public import OmegaInit.Data.BEq

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Array
export _root_.Array (append_left_le append_left_lt empty_le empty_lt_push instAsymmLt instDecidableLEOfDecidableEqOfDecidableLT instDecidableLTOfDecidableEq instReflLeOfIrreflLt instTransLeOfLawfulOrderLTOfIsLinearOrder instTransLt le_append_left le_empty le_of_lt le_refl le_toList le_trans lex_empty lex_eq_false_iff_exists lex_eq_false_iff_ge lex_eq_true_iff_exists lex_eq_true_iff_lt lex_toList ltIrrefl lt_asymm lt_iff_exists lt_irrefl lt_toList lt_trans map_le map_lt not_lt not_lt_empty not_lt_iff_ge singleton_lex_singleton)
end Omega.Array
namespace Omega.List
export _root_.List (le_toArray lex_toArray lt_toArray)
end Omega.List
