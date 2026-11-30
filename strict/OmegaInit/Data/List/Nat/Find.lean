/-
Copyright (c) 2024 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import OmegaInit.GetElem
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.List.BasicAux
import OmegaInit.Data.List.Find
import OmegaInit.Data.List.Nat.Range
import OmegaInit.Data.List.Nat.TakeDrop
import OmegaInit.Data.List.TakeDrop
import OmegaInit.Data.Option.Lemmas
import OmegaInit.Data.Prod
import OmegaInit.Omega

port_private_declaration List.find?_eq_some_iff_getElem._proof_1 by_constructive_rules keeping_private_names
port_proof List.find?_eq_some_iff_getElem._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.find?_eq_some_iff_getElem._proof_1_4 by_constructive_rules keeping_private_names
port_proof List.find?_eq_some_iff_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.findIdx?_eq_some_le_of_findIdx?_eq_some from OmegaChecks.InitPort.Alternatives.ArrayFind by_constructive_rules keeping_private_names
