module
public import Init.Data.Vector.Lex
public import OmegaInit.Data.Array.Lex.Basic
public import OmegaInit.Data.BEq
public import OmegaInit.Data.Vector.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Vector
export _root_.Vector (append_left_le append_left_lt empty_le instAsymmLt instDecidableLEOfDecidableEqOfDecidableLT instDecidableLTOfDecidableEq instReflLeOfIrreflLt instTransLeOfLawfulOrderLTOfIsLinearOrder instTransLt le_empty le_of_lt le_refl le_toArray le_toList le_trans lex_empty lex_eq_false_iff_exists lex_eq_false_iff_ge lex_eq_true_iff_exists lex_eq_true_iff_lt lex_toArray lex_toList ltIrrefl lt_asymm lt_iff_exists lt_irrefl lt_toArray lt_toList lt_trans map_le map_lt mk_le_mk mk_lex_mk mk_lt_mk not_lt not_lt_empty not_lt_iff_ge singleton_lex_singleton)
end Omega.Vector
