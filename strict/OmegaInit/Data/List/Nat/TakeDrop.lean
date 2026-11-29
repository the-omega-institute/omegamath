/-
Copyright (c) 2014 Parikshit Khanna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro
-/
module

prelude
import OmegaInit.Data.List.BasicAux
public import OmegaInit.Data.List.Lemmas
public import OmegaInit.Data.Nat.MinMax
import OmegaInit.ByCases
import OmegaInit.Data.Bool
import OmegaInit.Data.List.Find
import OmegaInit.Data.List.Impl
import OmegaInit.Data.List.Sublist
import OmegaInit.Data.List.TakeDrop
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.Option.Lemmas
import OmegaInit.Omega

port_private_declaration List.length_take.match_1_1 by_constructive_rules
port_proof List.length_take._f by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.length_take by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.length_take_le' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_take' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_take by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_drop._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.lt_length_drop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_drop' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_drop by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration List.take_take.match_1_1 by_constructive_rules keeping_private_names
port_proof List.take_take._f by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.take_take by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.length_take_of_le by_constructive_rules keeping_private_names with_pinned_visibility
