/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.Function
public meta import OmegaInit.Prelude

/- Lean.Grind.leftInv would choose an element from every nonempty type by inverting
the injection a ↦ some ⟨a⟩ at none. The reduction is checked by
OmegaChecks.InitBoundaries.choiceFromLeftInv. The statement of Lean.Grind.leftInv_eq
mentions this same leftInv, as checked by ChoiceTypeDependencyCheck. -/

port_definition Lean.Grind.leftInvUnexpander with_meta_code

/- The pinned app_unexpander attribute is attached to Lean.Grind.leftInv.
Registering that attribute requires the same leftInv declaration. -/
