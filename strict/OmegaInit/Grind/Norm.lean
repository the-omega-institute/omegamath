/-
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Prelude

port_proof Lean.Grind.imp_false_eq by_reflexivity
port_proof Nat.lt.eq_1

/- Lean.Grind.iff_eq converts an equivalence P ↔ Q to P = Q, as checked in
InitBoundaries.propextFromGrindIffEq. Specializing Lean.Grind.not_eq_prop at P and ¬P
gives double-negation elimination. Applying it to equality of equivalent propositions
recovers propext, as checked in InitBoundaries.propextFromNotEqProp. -/
