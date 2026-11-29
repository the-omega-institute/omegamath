/-
Copyright (c) 2024 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Kim Morrison
-/
module

prelude
import all OmegaInit.Data.Array.Lex.Basic
public import OmegaInit.Data.Array.Lex.Basic
import OmegaInit.Data.Range.Polymorphic.NatLemmas
public import OmegaInit.Data.BEq
import OmegaInit.Data.Array.DecidableEq
import OmegaInit.Data.Array.Lemmas
import all OmegaInit.Data.Array.Basic
import OmegaInit.Data.List.ToArray
import OmegaInit.Data.Bool
import OmegaInit.Data.List.Lex
import OmegaInit.Data.Range.Polymorphic.Lemmas

port_proof Array.empty_le by_constructive_casts
port_proof Array.le_of_lt by_constructive_casts
port_proof Array.le_refl by_constructive_casts
port_proof Array.le_toList by_constructive_casts
port_alternative_proof Array.le_trans from OmegaChecks.InitPort.Alternatives.ArrayLex
port_alternative_proof Array.lex_empty from OmegaChecks.InitPort.Alternatives.ArrayLex
port_proof Array.lt_asymm by_constructive_casts
port_proof Array.lt_irrefl by_constructive_casts
port_proof Array.lt_toList by_constructive_casts
port_proof Array.lt_trans by_constructive_casts
port_proof Array.not_lt by_constructive_casts
port_proof Array.not_lt_empty by_constructive_casts
port_proof Array.not_lt_iff_ge by_constructive_casts
port_proof List.le_toArray by_constructive_casts
port_alternative_proof List.lex_toArray from OmegaChecks.InitPort.Alternatives.ArrayLex
port_proof List.lt_toArray by_constructive_casts
port_proof Array.instAsymmLt by_constructive_casts
port_proof Array.instReflLeOfIrreflLt by_constructive_casts
port_definition Array.instTransLeOfLawfulOrderLTOfIsLinearOrder with_native_code by_constructive_casts with_pinned_visibility
port_definition Array.instTransLt with_native_code by_constructive_casts with_pinned_visibility
port_proof Array.lex_eq_false_iff_exists by_constructive_casts
port_proof Array.lex_eq_true_iff_exists by_constructive_casts
port_proof Array.lex_toList by_reflexivity
port_proof Array.ltIrrefl by_constructive_casts
port_proof Array.singleton_lex_singleton by_constructive_casts
port_proof List.le_toArray._simp_1 by_reflexivity
port_proof List.lt_toArray._simp_1 by_reflexivity
port_proof Array.append_left_le by_constructive_casts
port_proof Array.append_left_lt by_constructive_casts
port_proof Array.empty_lt_push by_constructive_casts
port_proof Array.le_append_left by_constructive_casts
port_proof Array.le_empty by_constructive_casts
port_alternative_proof Array.lex_eq_false_iff_ge from OmegaChecks.InitPort.Alternatives.ArrayLex
port_alternative_proof Array.lex_eq_true_iff_lt from OmegaChecks.InitPort.Alternatives.ArrayLex
port_proof Array.lt_iff_exists by_constructive_casts
port_proof Array.map_le by_constructive_casts
port_proof Array.map_lt by_constructive_casts
port_proof Array.instDecidableLEOfDecidableEqOfDecidableLT._proof_1 by_constructive_casts
port_proof Array.instDecidableLTOfDecidableEq._proof_1 by_constructive_casts
port_definition Array.instDecidableLEOfDecidableEqOfDecidableLT with_native_code by_constructive_casts with_pinned_visibility
port_definition Array.instDecidableLTOfDecidableEq with_native_code by_constructive_casts with_pinned_visibility

attribute [instance] Omega.Array.ltIrrefl Omega.Array.instReflLeOfIrreflLt
  Omega.Array.instTransLt Omega.Array.instTransLeOfLawfulOrderLTOfIsLinearOrder Omega.Array.instAsymmLt
  Omega.Array.instDecidableLTOfDecidableEq Omega.Array.instDecidableLEOfDecidableEqOfDecidableLT

port_deprecation Array.not_lt_iff_ge

/- Open at the official types. The witnesses in OmegaChecks.InitBoundaries.AbstractOrder
and OmegaChecks.InitBoundaries.LexicographicOrder give the following consequences.

* Array.instIsLinearOrderOfLawfulOrderLT and Array.le_antisymm give double-negation
  elimination for arbitrary equalities (stableEqualityOfArrayOrder, stableEqualityOfArrayAntisymm).
* Array.instTotalLeOfAsymmLt and Array.le_total give weak excluded middle
  (weakMiddleOfArrayTotalInstance, weakMiddleOfArrayTotal).
* Array.le_iff_exists and Array.le_iff_lt_or_eq give excluded middle
  (excludedMiddleOfArrayLeExists, excludedMiddleOfArrayLeIffLTOrEq).
* Array.lt_of_le_of_lt gives equality or inequality for arbitrary elements
  (equalityCasesOfArrayComparison).
* Array.not_le and its deprecated spelling Array.not_le_iff_gt give excluded middle
  (LexicographicOrder.ofArrayNotLE).
-/
