/-
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Prelude

/- Open at its pinned type. `Lean.Grind.em` supplies excluded middle for every
proposition because `alreadyNorm` reduces to its argument. The implication to
`Classical.em` is checked by `OmegaChecks.InitBoundaries.GrindQuantifiers.ofNormalizedAlternatives`. -/

port_proof Lean.Grind.nestedProof by_reflexivity
port_proof Lean.Grind.nestedProof_congr

port_definition Lean.Grind.offset with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.eqBwdPattern keeping_private_names with_pinned_visibility
