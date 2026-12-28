/-
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Data.List.Basic
public import OmegaInit.Data.Order.Classes
import OmegaInit.Data.Order.Lemmas
public import OmegaInit.Data.BEq
import OmegaInit.Data.Bool
import OmegaInit.Data.List.Lemmas
public import OmegaInit.GetElem
import OmegaInit.PropLemmas
import OmegaInit.Data.Nat.Lemmas

port_proof List.lex_lt by_reflexivity
port_proof List.not_lex_lt by_reflexivity
port_proof List.not_lt by_reflexivity
port_proof List.not_lt_iff_ge by_reflexivity
port_proof List.nil_lex_cons'
port_proof List.nil_lt_cons

port_private_declaration List.lex_irrefl.match_1_1
port_private_declaration List.lex_irrefl.match_1_3
port_proof List.lex_irrefl by_constructive_casts
port_proof List.lt_irrefl
port_proof List.ltIrrefl
port_private_declaration List.not_lex_nil.match_1_1
port_proof List.not_lex_nil
port_private_declaration List.not_lt_nil.match_1_1
port_proof List.not_lt_nil
port_private_declaration List.nil_le.match_1_1
port_proof List.nil_le
port_private_declaration List.not_nil_lex_iff.match_1_1
port_proof List.not_nil_lex_iff by_constructive_casts
port_proof List.le_nil
port_private_declaration List.cons_lex_cons_iff.match_1_1
port_private_declaration List.cons_lex_cons_iff.match_1_3
port_proof List.cons_lex_cons_iff by_constructive_casts
port_proof List.cons_lt_cons_iff by_constructive_casts
port_alternative_proof List.cons_lt_cons_self from OmegaChecks.InitPort.Alternatives.ListLex
port_proof List.not_cons_lex_cons_iff by_constructive_casts
port_alternative_proof List.not_lt_of_cons_le_cons from OmegaChecks.InitPort.Alternatives.ListLex
port_alternative_proof List.le_of_cons_le_cons from OmegaChecks.InitPort.Alternatives.ListLex
port_proof List.le_refl using Omega.List.lt_irrefl
port_proof List.instReflLeOfIrreflLt
port_private_declaration List.lex_trans.match_1_1
port_private_declaration List.lex_trans.match_1_3
port_proof List.lex_trans by_constructive_casts
port_proof List.lt_trans
port_definition List.instTransLt
port_alternative_proof List.lex_asymm from OmegaChecks.InitPort.Alternatives.ListLex
port_proof List.lt_asymm
port_proof List.instAsymmLt
port_alternative_proof List.le_of_lt from OmegaChecks.InitPort.Alternatives.ListLex
port_proof List.append_left_lt by_constructive_casts
port_alternative_proof List.append_left_le from OmegaChecks.InitPort.Alternatives.ListLex
port_alternative_proof List.le_append_left from OmegaChecks.InitPort.Alternatives.ListLex
port_alternative_proof List.map_lt from OmegaChecks.InitPort.Alternatives.ListLex

port_proof List.IsPrefix.le by_constructive_casts
port_alternative_proof List.map_le from OmegaChecks.InitPort.Alternatives.ListLex
port_alternative_proof List.lt_iff_exists from OmegaChecks.InitPort.Alternatives.ListLex
port_alternative_proof List.le_trans from OmegaChecks.InitPort.Alternatives.ListLex
port_definition List.instTransLeOfIsLinearOrderOfLawfulOrderLT
port_proof List.lex.eq_1 by_reflexivity
port_alternative_proof List.lex.eq_2 from OmegaChecks.InitPort.Alternatives.ListLex
port_proof List.lex.eq_3 by_reflexivity
port_private_declaration List.lex.match_1.splitter
port_proof List.lex.eq_def by_constructive_casts
port_alternative_proof List.lex_eq_true_iff_lex from OmegaChecks.InitPort.Alternatives.ListLex
port_alternative_proof List.lex_eq_decide_lex from OmegaChecks.InitPort.Alternatives.ListLex
port_proof List.lex_eq_false_iff_not_lex by_constructive_casts
port_alternative_proof List.lex_eq_true_iff_lt from OmegaChecks.InitPort.Alternatives.ListLex
port_alternative_proof List.lex_eq_false_iff_ge from OmegaChecks.InitPort.Alternatives.ListLex
port_alternative_proof List.lex_eq_true_iff_exists from OmegaChecks.InitPort.Alternatives.ListLex
port_alternative_proof List.lex_eq_false_iff_exists from OmegaChecks.InitPort.Alternatives.ListLex

attribute [instance] Omega.List.ltIrrefl Omega.List.instReflLeOfIrreflLt
  Omega.List.instTransLt Omega.List.instTransLeOfIsLinearOrderOfLawfulOrderLT Omega.List.instAsymmLt

/- The following original types have checked logical consequences. The named witnesses
are in OmegaChecks.InitBoundaries.AbstractOrder and OmegaChecks.InitBoundaries.LexicographicOrder.

* List.not_le and List.not_le_iff_gt imply excluded middle (LexicographicOrder.ofListNotLE).
* List.cons_le_cons_iff implies excluded middle (excludedMiddleOfConsLe).
* List.instLawfulOrderLTOfAsymmLt implies excluded middle (excludedMiddleOfListOrderLT).
* List.le_iff_lt_or_eq implies excluded middle (excludedMiddleOfListLeIffLTOrEq).
* List.le_iff_exists implies excluded middle (excludedMiddleOfListLeExists).
* List.le_total on small types is equivalent to weak excluded middle (listTotalIffWeakMiddle).
  The same condition suffices at any universe (listTotalOfWeakMiddle). List.le_total_of_asymm
  and List.instTotalLeOfAsymmLt carry the same comparison.
* List.not_lex_total is equivalent to a ≠ b ∨ ¬¬a = b for all a and b (lexTotalIffWeakEquality).
  For a fixed carrier, lexTotalAt uses this condition only on its own elements.
  ForkFrame.lexTotalCountermodel exhibits two lists ordered in opposite directions at two
  leaves, although the required comparison of opposite head edges holds at every world.
* List.left_le_left_of_cons_le_cons gives ¬¬a = b → a = b (stableEqualityOfHeadLE).
* List.instIsLinearOrder gives ¬¬a = b → a = b (stableEqualityOfListOrder).
* List.lt_of_le_of_lt gives a = b ∨ a ≠ b for arbitrary a and b (equalityCasesOfListComparison).
-/
