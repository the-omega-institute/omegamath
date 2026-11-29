/-
Copyright (c) 2021 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner, Mario Carneiro
-/
module
prelude
public import OmegaInit.Data.Array.Lemmas
import all OmegaInit.Data.List.Attach
import all OmegaInit.Data.Array.Basic

port_proof Array.attachWith._proof_1
port_definition Array.attachWith with_native_code with_pinned_visibility
port_proof Array.attach._proof_1
port_definition Array.attach with_native_code with_pinned_visibility
port_definition Array.unattach with_native_code with_pinned_visibility
port_alternative_proof Array.toList_attach._proof_1 from OmegaChecks.InitPort.Alternatives.ArrayAttachments
port_proof Array.toList_attachWith by_reflexivity
port_proof Array.toList_attach by_reflexivity
port_proof Array.toList_unattach by_constructive_casts
port_alternative_proof Array.unattach_attach from OmegaChecks.InitPort.Alternatives.ArrayAttachments
port_alternative_proof Array.size_attachWith from OmegaChecks.InitPort.Alternatives.ArrayAttachments

port_alternative_proof List.attach_toArray._proof_1 from OmegaChecks.InitPort.Alternatives.ArrayAttachments
port_proof List.attach_toArray by_reflexivity
port_alternative_proof Array.size_unattach from OmegaChecks.InitPort.Alternatives.ArrayAttachments
