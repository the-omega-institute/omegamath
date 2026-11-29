/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Char.Basic
import OmegaInit.Data.Char.Lemmas
public import OmegaInit.Data.Order.Classes
import OmegaInit.Data.Order.Factories

port_proof Char.instIsLinearOrder by_constructive_rules
attribute [instance] Omega.Char.instIsLinearOrder

namespace Omega.Char

public instance instLawfulOrderLT : Std.LawfulOrderLT Char where
  lt_iff _ _ := Iff.intro
    (fun h => And.intro (Nat.le_of_lt h) (Char.not_le.mpr h))
    (fun h => Char.not_le.mp h.right)

end Omega.Char

/- The pinned proof of the strict-order law calls three generated equalities
of propositions. Each uses propositional extensionality:
* Char.instLawfulOrderLT._simp_1 equates the reversed strict comparison to the
  negation of the non-strict comparison.
* Char.instLawfulOrderLT._simp_2 equates implication to a disjunction for a
  decidable antecedent.
* Char.instLawfulOrderLT._simp_3 equates totality at a pair of elements to True. -/
