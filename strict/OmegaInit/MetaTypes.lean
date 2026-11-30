/-
Copyright (c) Leonardo de Moura. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Core

noncomputable section

public section

port_inductive Lean.Meta.Occurrences

namespace Omega

inductive Lean.Meta.EtaStructMode where
  | «all»
  | notClasses
  | «none»

inductive Lean.Meta.TransparencyMode where
  | «all»
  | «default»
  | reducible
  | instances
  | «none»
  | «implicit»

end Omega

/- Open constructor proposition equalities at their pinned types.
Lean.Module.mk.injEq, Lean.NameGenerator.mk.injEq, Lean.Meta.ExtractLetsConfig.mk.injEq,
Lean.Meta.LiftLetsConfig.mk.injEq, Lean.Meta.Occurrences.neg.injEq,
Lean.Meta.Occurrences.pos.injEq, Lean.Meta.Command.ReduceConfig.mk.injEq,
Lean.Meta.DSimp.Config.mk.injEq, Lean.Meta.Simp.Config.mk.injEq,
Lean.Meta.Simp.ConfigCtx.mk.injEq, Lean.Meta.Simp.NormCastConfig.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/

port_definition Lean.Meta.TransparencyMode._sizeOf_1 keeping_private_names with_pinned_visibility
port_definition Lean.Meta.TransparencyMode._sizeOf_inst keeping_private_names with_pinned_visibility
attribute [instance] Omega.Lean.Meta.TransparencyMode._sizeOf_inst
port_proof Lean.Meta.TransparencyMode.all.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Meta.TransparencyMode.default.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Meta.TransparencyMode.implicit.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Meta.TransparencyMode.instances.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Meta.TransparencyMode.none.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Meta.TransparencyMode.reducible.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Meta.Occurrences._sizeOf_1 keeping_private_names with_pinned_visibility
port_definition Lean.Meta.Occurrences._sizeOf_inst keeping_private_names with_pinned_visibility
attribute [instance] Omega.Lean.Meta.Occurrences._sizeOf_inst
port_proof Lean.Meta.Occurrences.all.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Meta.Occurrences.neg.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Meta.Occurrences.pos.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
