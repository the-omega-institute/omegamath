/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.SimpLemmas
import OmegaInit.PropLemmas

port_alternative_proof Lean.Sym.cond_cond_congr from OmegaChecks.InitPort.Alternatives.Logic
port_alternative_proof Lean.Sym.cond_cond_eq_false from OmegaChecks.InitPort.Alternatives.Logic
port_alternative_proof Lean.Sym.cond_cond_eq_true from OmegaChecks.InitPort.Alternatives.Logic
port_alternative_proof Lean.Sym.decide_eq_congr from OmegaChecks.InitPort.Alternatives.Logic
port_alternative_proof Lean.Sym.decide_isFalse from OmegaChecks.InitPort.Alternatives.Logic
port_alternative_proof Lean.Sym.decide_isFalse_congr from OmegaChecks.InitPort.Alternatives.Logic
port_alternative_proof Lean.Sym.decide_isTrue from OmegaChecks.InitPort.Alternatives.Logic
port_alternative_proof Lean.Sym.decide_isTrue_congr from OmegaChecks.InitPort.Alternatives.Logic
port_alternative_proof Lean.Sym.decide_prop_eq_false from OmegaChecks.InitPort.Alternatives.Logic
port_alternative_proof Lean.Sym.decide_prop_eq_true from OmegaChecks.InitPort.Alternatives.Logic
port_proof Lean.Sym.dite_cond_congr by_constructive_casts
port_alternative_proof Lean.Sym.dite_false from OmegaChecks.InitPort.Alternatives.Logic
port_alternative_proof Lean.Sym.dite_false_congr from OmegaChecks.InitPort.Alternatives.Logic
port_alternative_proof Lean.Sym.dite_true from OmegaChecks.InitPort.Alternatives.Logic
port_alternative_proof Lean.Sym.dite_true_congr from OmegaChecks.InitPort.Alternatives.Logic
port_alternative_proof Lean.Sym.ite_cond_congr from OmegaChecks.InitPort.Alternatives.Logic
port_proof Lean.Sym.ite_false by_constructive_casts
port_proof Lean.Sym.ite_false_congr by_constructive_casts
port_alternative_proof Lean.Sym.ite_of_decide_eq_false from OmegaChecks.InitPort.Alternatives.Logic
port_alternative_proof Lean.Sym.ite_of_decide_eq_false_congr from OmegaChecks.InitPort.Alternatives.Logic
port_proof Lean.Sym.ite_of_decide_eq_true by_constructive_casts
port_alternative_proof Lean.Sym.ite_of_decide_eq_true_congr from OmegaChecks.InitPort.Alternatives.Logic
port_proof Lean.Sym.ite_true by_constructive_casts
port_proof Lean.Sym.ite_true_congr by_constructive_casts

/- SymbolicComparison in OmegaChecks.InitInventory.EqualityNormalization pairs the
positive and negative rules for each numeric or character comparison, Boolean
equality and string equality. A pair is equivalent to equality of all logically
equivalent observations of that relation, together with normalization of one
successful observation to True and one failed observation to False. For Fin and
BitVec the characterization quantifies over all widths, including width zero.
The divisibility equivalences take the decision procedure explicitly, and their
specializations at the pinned decisions have the original types. String order is
characterized by StringComparison below.

The positive equality rule alone is equivalent to identifying (a = a) with True
for every a, by eqTrueIffDiagonal. The four contextual rules for conjunction and
disjunction are equivalent to their normalized True/False-antecedent cases.
Given the full eq_self rule, ne_self is equivalent to (¬ True) = False. -/

/- Open original types. The pinned proof of each declaration below uses propext.
Lean.Sym.and_eq_false_left Lean.Sym.and_eq_left Lean.Sym.ne_self Lean.Sym.not_false_eq
Lean.Sym.not_true_eq Lean.Sym.or_eq_right Lean.Sym.or_eq_true_left Lean.Sym.BitVec.eq_eq_false
Lean.Sym.BitVec.eq_eq_true Lean.Sym.Char.eq_eq_false Lean.Sym.Char.eq_eq_true
Lean.Sym.Char.le_eq_false Lean.Sym.Char.le_eq_true Lean.Sym.Char.lt_eq_false
Lean.Sym.Char.lt_eq_true Lean.Sym.Fin.eq_eq_false Lean.Sym.Fin.eq_eq_true Lean.Sym.Int.dvd_eq_false
Lean.Sym.Int.dvd_eq_true Lean.Sym.Int.eq_eq_false Lean.Sym.Int.eq_eq_true Lean.Sym.Int.le_eq_false
Lean.Sym.Int.le_eq_true Lean.Sym.Int.lt_eq_false Lean.Sym.Int.lt_eq_true Lean.Sym.Int16.eq_eq_false
Lean.Sym.Int16.eq_eq_true Lean.Sym.Int32.eq_eq_false Lean.Sym.Int32.eq_eq_true
Lean.Sym.Int64.eq_eq_false Lean.Sym.Int64.eq_eq_true Lean.Sym.Int8.eq_eq_false
Lean.Sym.Int8.eq_eq_true Lean.Sym.Nat.dvd_eq_false Lean.Sym.Nat.dvd_eq_true Lean.Sym.Nat.eq_eq_false
Lean.Sym.Nat.eq_eq_true Lean.Sym.Nat.le_eq_false Lean.Sym.Nat.le_eq_true Lean.Sym.Nat.lt_eq_false
Lean.Sym.Nat.lt_eq_true Lean.Sym.Rat.eq_eq_false Lean.Sym.Rat.eq_eq_true Lean.Sym.String.eq_eq_false
Lean.Sym.String.eq_eq_true Lean.Sym.UInt16.eq_eq_false Lean.Sym.UInt16.eq_eq_true
Lean.Sym.UInt16.le_eq_false Lean.Sym.UInt16.le_eq_true Lean.Sym.UInt16.lt_eq_false
Lean.Sym.UInt16.lt_eq_true Lean.Sym.UInt32.eq_eq_false Lean.Sym.UInt32.eq_eq_true
Lean.Sym.UInt32.le_eq_false Lean.Sym.UInt32.le_eq_true Lean.Sym.UInt32.lt_eq_false
Lean.Sym.UInt32.lt_eq_true Lean.Sym.UInt64.eq_eq_false Lean.Sym.UInt64.eq_eq_true
Lean.Sym.UInt64.le_eq_false Lean.Sym.UInt64.le_eq_true Lean.Sym.UInt64.lt_eq_false
Lean.Sym.UInt64.lt_eq_true Lean.Sym.UInt8.eq_eq_false Lean.Sym.UInt8.eq_eq_true
Lean.Sym.UInt8.le_eq_false Lean.Sym.UInt8.le_eq_true Lean.Sym.UInt8.lt_eq_false
Lean.Sym.UInt8.lt_eq_true -/

/- Open finite comparison rules. NaturalComparison in EqualityNormalization proves each rule
equivalent to the matching Nat comparison rule.
Lean.Sym.BitVec.le_eq_false Lean.Sym.BitVec.le_eq_true Lean.Sym.BitVec.lt_eq_false
Lean.Sym.BitVec.lt_eq_true Lean.Sym.Fin.le_eq_false Lean.Sym.Fin.le_eq_true Lean.Sym.Fin.lt_eq_false
Lean.Sym.Fin.lt_eq_true -/

/- Open: Lean.Sym.Bool.eq_eq_true is equivalent to the two closed equations
(true = true) = True and (false = false) = True. Lean.Sym.Bool.eq_eq_false is
equivalent to (false = true) = False and (true = false) = False.
BooleanReflection.positiveBooleanIff and negativeBooleanIff prove both directions. -/

/- Open reflection rules. BooleanReflection derives (false = true) = False from each rule.
Lean.Sym.Int16.le_eq_false Lean.Sym.Int16.lt_eq_false
Lean.Sym.Int32.le_eq_false Lean.Sym.Int32.lt_eq_false Lean.Sym.Int64.le_eq_false
Lean.Sym.Int64.lt_eq_false Lean.Sym.Int8.le_eq_false Lean.Sym.Int8.lt_eq_false
Lean.Sym.Rat.lt_eq_false -/

/- Open reflection rules. BooleanReflection derives (true = true) = True from each rule.
Lean.Sym.Int16.le_eq_true Lean.Sym.Int16.lt_eq_true
Lean.Sym.Int32.le_eq_true Lean.Sym.Int32.lt_eq_true Lean.Sym.Int64.le_eq_true
Lean.Sym.Int64.lt_eq_true Lean.Sym.Int8.le_eq_true Lean.Sym.Int8.lt_eq_true Lean.Sym.Rat.lt_eq_true -/

/- Open rational comparison. BooleanReflection.ratLEFalse derives (true = false) = False.
Lean.Sym.Rat.le_eq_false -/

/- Open rational comparison. BooleanReflection.ratLETrue derives (false = false) = True.
Lean.Sym.Rat.le_eq_true -/

/- Open string comparisons. StringComparison.ltTrue and ltFalse prove the two strict rules
equivalent to reflection of lexicographic order on arbitrary lists of Unicode characters.
StringComparison.leTrue and leFalse give the same result for negation of the reverse order.
Lean.Sym.String.lt_eq_true Lean.Sym.String.lt_eq_false
Lean.Sym.String.le_eq_true Lean.Sym.String.le_eq_false -/
