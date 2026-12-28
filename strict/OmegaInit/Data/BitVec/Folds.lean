/-
Copyright (c) 2023 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Hendrix, Harun Khan
-/
module

prelude
import all OmegaInit.Data.BitVec.Basic
public import OmegaInit.Data.BitVec.Basic
public import OmegaInit.Ext
import OmegaInit.Data.BitVec.Lemmas
import OmegaInit.Data.Fin.Iterate
import OmegaInit.Data.Fin.Lemmas
import OmegaInit.Data.Nat.Order
import OmegaInit.Data.Order.Lemmas
import OmegaInit.Omega
import OmegaInit.Data.Option.Basic

port_definition BitVec.iunfoldr with_native_code with_pinned_visibility
port_private_declaration BitVec.iunfoldr.fst_eq.match_1_1 keeping_private_names
port_private_declaration BitVec.iunfoldr_getLsbD'.match_1_1 keeping_private_names
port_proof BitVec.iunfoldr.fst_eq by_constructive_rules keeping_private_names
port_private_declaration BitVec.iunfoldr.eq_test by_constructive_rules
port_proof BitVec.iunfoldr_getLsbD' by_constructive_rules keeping_private_names
port_proof BitVec.iunfoldr_getLsbD by_constructive_rules
port_proof BitVec.iunfoldr_replace._proof_1 by_constructive_rules
port_proof BitVec.iunfoldr_replace by_constructive_rules keeping_private_names
port_proof BitVec.iunfoldr_replace_snd by_constructive_rules keeping_private_names
