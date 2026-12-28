/-
Copyright (c) 2023 Miyahara Kō. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miyahara Kō
-/
module
prelude
public import OmegaInit.WF
import OmegaInit.NotationExtra
import OmegaInit.WFTactics

port_proof Acc.wfRel._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Acc.wfRel with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.Acc.wfRel

namespace Omega.Acc

@[specialize, elab_as_elim] public noncomputable def recC.{v, u_1} {α : Sort u_1} {r : α → α → Prop}
    {motive : (a : α) → Omega.Acc r a → Sort v}
    (intro : (x : α) → (h : ∀ y, r y x → Omega.Acc r y) →
      ((y : α) → (hr : r y x) → motive y (h y hr)) → motive x (Omega.Acc.intro x h))
    {a : α} (t : Omega.Acc r a) : motive a t := Omega.Acc.rec intro t

end Omega.Acc

port_proof Acc.rec_eq_recC by_reflexivity
port_private_declaration Acc.recC.eq_def keeping_private_names from OmegaChecks.InitPort.Alternatives.GeneratedProofs
port_pointwise_code Acc.recC using Omega.Acc.recC.eq_def
port_definition Acc.ndrecC with_native_code keeping_private_names with_pinned_visibility
port_definition Acc.ndrecOnC with_native_code keeping_private_names with_pinned_visibility
port_definition WellFounded.fixFC with_native_code keeping_private_names with_pinned_visibility
port_proof Acc.ndrec_eq_ndrecC by_reflexivity
port_proof Acc.ndrecOn_eq_ndrecOnC by_reflexivity
port_proof WellFounded.fixF_eq_fixFC by_reflexivity

port_private_declaration WellFounded.fixC._proof_1 by_constructive_rules keeping_private_names
port_private_declaration WellFounded.fixC._proof_2 by_constructive_rules keeping_private_names
port_definition WellFounded.fixC with_native_code keeping_private_names with_pinned_visibility
port_proof WellFounded.fix_eq_fixC by_reflexivity
port_proof Acc.ndrec.eq_1 by_reflexivity
port_proof Acc.ndrecC.eq_1 by_reflexivity
port_proof Acc.ndrecOn.eq_1 by_reflexivity
port_proof Acc.ndrecOnC.eq_1 by_reflexivity
port_proof WellFounded.fixF.eq_1 by_reflexivity

attribute [csimp] Omega.Acc.rec_eq_recC Omega.Acc.ndrec_eq_ndrecC Omega.Acc.ndrecOn_eq_ndrecOnC
  Omega.WellFounded.fixF_eq_fixFC Omega.WellFounded.fix_eq_fixC

port_private_declaration WellFounded.fixFC.eq_1 by_reflexivity exposing_proof
port_defeq_tags

attribute [inline] Omega.Acc.ndrecC Omega.Acc.ndrecOnC Omega.WellFounded.fixFC
attribute [specialize] Omega.WellFounded.fixC
attribute [irreducible] Omega.Acc.recC
